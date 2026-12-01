;;;; src/cli.lisp — the `shuttle' command: install, bundle and minify JavaScript, without node.
;;;;
;;;;   shuttle install [name[@range] ...]   resolve, verify and unpack into ./node_modules
;;;;                                        (--production / --omit=dev skips devDependencies)
;;;;   shuttle bundle <entry> [-o out]      one entry module -> one script
;;;;   shuttle minify <file> [-o out]       strip comments and insignificant whitespace
;;;;   shuttle version | help
;;;;
;;;; INSTALL PREFERS THE LOCKFILE.  With a shuttle-lock.json that still satisfies what
;;;; package.json declares, it installs exactly those bytes and never asks the registry what a
;;;; range means today.  When the lockfile no longer covers the declared ranges -- someone edited
;;;; package.json -- it says so and re-resolves, rather than quietly installing a version nobody
;;;; asked for any more.  --frozen turns that into an error instead, which is what CI wants.
;;;;
;;;; MAIN takes the argument list and RETURNS an exit code; it never quits.  bin/shuttle quits
;;;; with what it returns, and the tests call it in the image -- which is also how a Lisp machine
;;;; with no shell runs it: (shuttle.cli:main '("--help")).

(defpackage #:shuttle.cli
  (:use #:cl)
  (:import-from #:shuttle
   #:parse-json-file #:jsref #:jsstr
   #:parse-range #:comparator-op #:comparator-version #:semver-string
   #:*target-node* #:project-dependencies #:read-lockfile #:lock-covers-p #:tree-nodes
   #:install-locked #:install-tree #:node-children #:node-resolved #:resolved-version
   #:save-range-for #:save-dependencies #:write-lockfile
   #:bundle #:bundle-error #:bundle-error-text
   #:minify-source #:minify-error #:minify-error-text #:slurp-file
   #:registry-error #:registry-error-text)
  (:export #:main #:usage))

(in-package #:shuttle.cli)

(defun usage (stream)
  (format stream "usage: shuttle COMMAND [ARGS]

Install, bundle and minify JavaScript, without node.

commands:
  install [name[@range] ...]   resolve, verify and unpack into ./node_modules.  With a
                               shuttle-lock.json that still covers package.json, install
                               exactly what it pins; naming packages adds them to the project.
      --frozen                 fail, rather than re-resolve, when the lockfile no longer
                               covers what package.json declares
      --production, --omit=dev skip devDependencies
      --target-node V          the Node version engines.node is checked against
                               (default: the project's own engines.node)
      --into DIR               where to unpack (default: node_modules)
      --lockfile FILE          (default: shuttle-lock.json)
      --no-save                do not record named packages in package.json
  bundle ENTRY [-o OUT] [--no-minify] [--global-name NAME]
                               one ES module graph -> one script (stdout without -o)
  minify FILE [-o OUT]         strip comments and insignificant whitespace
  version                      print shuttle's version
  help                         this text

options:
  -h, --help                   this text

environment:
  LISP   the Lisp bin/shuttle runs on (default: sbcl)
"))

;;; Leaving a command early: a usage error is 2, a failure at run time is 1.
(defun fail (code control &rest args)
  (format *error-output* "~&~?~%" control args)
  (when (= code 2) (terpri *error-output*) (usage *error-output*))
  (throw 'exit code))

(defparameter *value-flags* '("--into" "--lockfile" "--target-node" "-o" "--global-name")
  "Flags that take a separate value.  The VALUE is not a positional argument, and treating it as
one made `--target-node v20.20.2` try to install a package called v20.20.2 -- a flag's value does
not start with a dash, so filtering on dashes alone cannot see it.")

(defun %arg-after (flag args) (let ((p (member flag args :test #'string=))) (second p)))
(defun %flagp (flag args) (and (member flag args :test #'string=) t))

(defun %positional (args)
  (let ((out '()) (rest (remove nil args)))
    (loop while rest
          do (let ((a (pop rest)))
               (cond ((member a *value-flags* :test #'string=) (pop rest))   ; drop its value too
                     ((and (plusp (length a)) (char= (char a 0) #\-)))       ; a flag
                     (t (push a out)))))
    (nreverse out)))

(defun %split-spec (spec)
  "`name`, `name@range`, `@scope/name@range` -> (NAME . RANGE), defaulting to `*`."
  (let ((at (position #\@ spec :start (if (and (plusp (length spec)) (char= (char spec 0) #\@)) 1 0))))
    (if at (cons (subseq spec 0 at) (subseq spec (1+ at))) (cons spec "*"))))

(defun %project-engine-node (path)
  "The project's declared `engines.node`, if it declares one."
  (let* ((json (parse-json-file path)) (e (and json (jsref json "engines"))))
    (and e (jsstr (jsref e "node")))))

(defun %engine-target (args)
  "What `engines.node` is measured against: --target-node, else the project's own declaration,
else nothing.  Never guessed -- see *TARGET-NODE*."
  (let ((flag (or (%arg-after "--target-node" args)
                  (let ((eq- (find-if (lambda (a) (and (> (length a) 14)
                                                       (string= "--target-node=" (subseq a 0 14))))
                                      args)))
                    (and eq- (subseq eq- 14))))))
    (cond (flag (string-left-trim "v" flag))
          ((probe-file "package.json")
           (let ((declared (%project-engine-node "package.json")))
             ;; A project declares a RANGE; the target has to be a version.  Take the lowest
             ;; version the range admits, which is the oldest runtime the project claims to run on
             ;; and therefore the conservative choice for what a dependency may assume.
             (and declared
                  (let ((r (parse-range declared)))
                    (and r (let ((lows (remove nil (mapcar (lambda (set)
                                                             (find :gte set :key #'comparator-op))
                                                           r))))
                             (and lows (semver-string (comparator-version (first lows))))))))))
          (t nil))))

(defun cmd-install (args)
  (let* ((frozen (%flagp "--frozen" args))
         (*target-node* (%engine-target args))
         (into (or (%arg-after "--into" args) "node_modules"))
         (lock (or (%arg-after "--lockfile" args) "shuttle-lock.json"))
         (named (mapcar #'%split-spec (remove "install" (%positional args) :test #'string=)))
         (save (and named (not (%flagp "--no-save" args)) (probe-file "package.json")))
         (dev (not (or (%flagp "--production" args) (%flagp "--omit=dev" args))))
         (existing-decls (and (probe-file "package.json")
                              (project-dependencies "package.json" :dev dev)))
         ;; NAMING A PACKAGE ADDS IT; IT DOES NOT REPLACE THE PROJECT.  `shuttle install chalk`
         ;; used to install chalk and nothing else, quietly emptying node_modules of everything
         ;; package.json already declared -- `npm install X` has never meant that.
         (declared (append named (remove-if (lambda (d) (assoc (car d) named :test #'string=))
                                            existing-decls)))
         ;; `--into node_modules` is where Node looks; the tree's own paths already begin with
         ;; `node_modules/`, so the destination ROOT is its parent.
         (dest (if (string= into "node_modules") "." into)))
    (unless declared
      (fail 1 "shuttle install: nothing to install.~%  ~
Name packages on the command line, or run where a package.json declares `dependencies`."))
    (let ((existing (and (probe-file lock) (not named)
                         (multiple-value-list (read-lockfile lock)))))
      (cond
        ((and existing (lock-covers-p (first existing) declared))
         (format t "~&using ~a (~d packages pinned)~%" lock (length (tree-nodes (first existing))))
         (let ((files (install-locked (first existing) dest)))
           (format t "~&~d packages, ~d files~%" (length (tree-nodes (first existing))) files)))
        (t
         (when (and existing frozen)
           (fail 1 "shuttle install --frozen: ~a no longer satisfies the declared dependencies.~%  ~
Re-run without --frozen to update it." lock))
         (when existing
           (format t "~&~a no longer covers the declared ranges; re-resolving~%" lock))
         (multiple-value-bind (tree n files) (install-tree declared :into dest :progress nil)
           ;; Record what was installed, or the next `shuttle install` forgets it.  npm saves by
           ;; default and so does this; --no-save is the way out.
           (when save
             (let ((adds (mapcar (lambda (d)
                                   (let ((hit (gethash (car d) (node-children tree))))
                                     (cons (car d)
                                           (save-range-for
                                            (cdr d)
                                            (and hit (resolved-version (node-resolved hit)))))))
                                 named)))
               (save-dependencies "package.json" adds)
               (format t "~&package.json  +~{~a~^ ~}~%" (mapcar #'car adds))))
           ;; The lockfile must describe the PROJECT, not just this invocation: after saving, the
           ;; declared set is whatever package.json now says, and locking only the names from the
           ;; command line would drop everything already there.
           (write-lockfile tree lock
                           :root-deps (if save
                                          (project-dependencies "package.json" :dev dev)
                                          declared))
           (format t "~&~d packages, ~d files~%~a written~%" n files lock)))))
    0))

(defun write-output (text out)
  "TEXT to the file OUT, or to stdout when OUT is NIL."
  (if out
      (progn (with-open-file (s out :direction :output :if-exists :supersede
                                    :external-format :utf-8)
               (write-string text s))
             (format t "~&~a  (~d bytes)~%" out (length text)))
      (write-string text *standard-output*))
  0)

(defun cmd-bundle (args)
  (let* ((pos (remove "bundle" (%positional args) :test #'string=))
         (entry (first pos))
         (out (%arg-after "-o" args))
         (minify (not (%flagp "--no-minify" args)))
         (global-name (%arg-after "--global-name" args)))
    (unless entry (fail 2 "shuttle bundle: which entry module?"))
    (write-output (handler-case (bundle entry :minify minify :global-name global-name)
                    (bundle-error (e) (fail 1 "shuttle bundle: ~a" (bundle-error-text e))))
                  out)))

(defun cmd-minify (args)
  (let* ((pos (remove "minify" (%positional args) :test #'string=))
         (file (first pos))
         (out (%arg-after "-o" args)))
    (unless file (fail 2 "shuttle minify: which file?"))
    (write-output (handler-case (minify-source (slurp-file file))
                    (minify-error (e) (fail 1 "shuttle minify: ~a" (minify-error-text e))))
                  out)))

(defun main (args)
  (let ((cmd (first args)))
    (catch 'exit
      (handler-case
          (cond ((or (member cmd '("help" "-h" "--help") :test #'string=)
                     (intersection args '("-h" "--help") :test #'string=))
                 (usage *standard-output*) 0)
                ((null cmd) (fail 2 "shuttle: which command?"))
                ((string= cmd "install") (cmd-install args))
                ((string= cmd "bundle") (cmd-bundle args))
                ((string= cmd "minify") (cmd-minify args))
                ((string= cmd "version")
                 (format t "shuttle ~a~%" (asdf:component-version (asdf:find-system "shuttle")))
                 0)
                (t (fail 2 "shuttle: unknown command ~s" cmd)))
        (registry-error (e) (fail 1 "shuttle: ~a" (registry-error-text e)))
        (cram:tar-error (e) (fail 1 "shuttle: ~a" (cram:tar-error-text e)))
        (error (e) (fail 1 "shuttle: ~a" e))))))
