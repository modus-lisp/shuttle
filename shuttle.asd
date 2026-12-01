;;;; shuttle.asd — a Lisp-native JavaScript engine.
(asdf:defsystem :shuttle
  :description "A Lisp-native JavaScript engine, clean-room (no FFI): source ->
bytecode -> stack VM, with objects built on dispatchable internal methods (the
host-binding seam a consumer like weft hangs DOM objects + reflow on). Oracle: test262."
  :version "0.0.1" :author "ynniv" :license "MIT"
  ;; comb is the org's regex library; its engine (ECMAScript RegExp semantics, with
  ;; \p{...} tables) was shuttle's own src/regex.lisp + src/unicode-props.lisp.
  :depends-on ("comb")
  :serial t
  :components ((:module "src" :serial t
                :components ((:file "packages") (:file "value") (:file "lex")
                             (:file "parse") (:file "module") (:file "compile") (:file "vm")
                             (:file "realm")
                             (:file "module-runtime")
                             (:file "regex")
                             ;; built-in method groups (one file per group)
                             (:module "builtins" :serial t
                              :components ((:file "array-iteration")
                                           (:file "array-mutators")
                                           (:file "array-search")
                                           (:file "array-transform")
                                           (:file "array-immutable")
                                           (:file "json")
                                           (:file "math-extra")
                                           (:file "number-methods")
                                           (:file "string-methods")
                                           (:file "map-set")
                                           (:file "weak")
                                           (:file "object-extras")
                                           (:file "date")
                                           (:file "regexp")
                                           (:file "string-regex")
                                           (:file "iterator")
                                           (:file "arraybuffer")
                                           (:file "typedarray")
                                           (:file "dataview")
                                           (:file "proxy") (:file "webcrypto")
                                           (:file "global-funcs")
                                           (:file "error-extra")
                                           (:file "bigint")
                                           (:file "annexb-string")
                                           (:file "disposable")
                                           (:file "function-extra")
                                           (:file "sharedarraybuffer")
                                           (:file "atomics")
                                           (:file "temporal-core")
                                           (:file "temporal-calendars")
                                           (:file "temporal-instant")
                                           (:file "temporal-plaintime")
                                           (:file "temporal-duration")
                                           (:file "temporal-plaindate")
                                           (:file "temporal-plainyearmonth")
                                           (:file "temporal-plainmonthday")
                                           (:file "temporal-plaindatetime")
                                           (:file "temporal-zoneddatetime")
                                           (:file "temporal-now")
                                           (:file "intl-core")
                                           (:file "intl-locale")
                                           (:file "intl-numberformat")
                                           (:file "intl-datetimeformat")
                                           (:file "intl-plural-list-relative")
                                           (:file "intl-collator-segmenter-displaynames")))
                             ;; after every global it names
                             (:file "threads"))))
  :in-order-to ((test-op (test-op "shuttle/test"))))

;;; The bundler is a separate system: the engine has no business depending on a file resolver,
;;; and a consumer embedding shuttle for scripting should not get one.
(asdf:defsystem :shuttle/semver
  :description "npm's version algebra: parse, compare, and range satisfaction.  Separate from the
engine -- a JS runtime has no business knowing about package versions, and a resolver should not
have to load an interpreter to compare two numbers."
  :depends-on ("shuttle")
  :serial t
  :components ((:module "src" :components ((:file "semver")))))

(asdf:defsystem :shuttle/npm
  :description "An npm client: resolve a dependency graph against a registry, verify every
tarball against the hash the registry published for it, and lay out a node_modules tree.

Depends on seal for TLS with real certificate validation -- fetching code over an unauthenticated
channel would make this strictly worse than the thing it replaces -- on natrium for SHA-512, and
on cram for gunzip and tar."
  :depends-on ("shuttle" "shuttle/semver" "shuttle/bundle" "seal" "seal/http" "natrium" "cram")
  :serial t
  :components ((:module "src" :serial t
                :components ((:file "registry") (:file "resolve") (:file "install")))))

(asdf:defsystem :shuttle/bundle
  :description "One script out of an ES module graph: resolve, order, splice. Replaces esbuild in
the deploy path, using shuttle's own parser for the modules and its own JSON for package.json."
  :version "0.0.1" :author "ynniv" :license "MIT"
  :depends-on (:shuttle)
  :components ((:module "src" :serial t
                :components ((:file "minify") (:file "bundle")))))

;;; The command a person types (bin/shuttle): MAIN takes the arguments and returns an exit code.
(asdf:defsystem :shuttle/cli
  :description "The shuttle command: install, bundle and minify JavaScript, without node."
  :depends-on ("shuttle/npm" "shuttle/bundle" "cram")
  :components ((:module "src" :components ((:file "cli")))))

;;; Every offline gate.  test262 (inspect/test262*.lisp, run262.sh) and the minifier's sweep of
;;; it (inspect/minify-gate.lisp) need a test262 checkout and minutes of CPU, so they are run
;;; by hand; see the README.
(asdf:defsystem :shuttle/test
  :depends-on ("shuttle" "shuttle/semver" "shuttle/bundle" "shuttle/npm" "shuttle/cli")
  :components ((:module "inspect"
                :serial t
                :components ((:file "gates")         ; a package per gate, seeing SHUTTLE's symbols
                             (:file "self-test")     ; the pipeline and the host-binding seam
                             (:file "module-gate")   ; every import/export form parses
                             (:file "bundle-gate")   ; the bundler, on fixtures it writes to /tmp
                             (:file "semver-gate")   ; 82,908 cases against npm's semver
                             (:file "npm-gate")      ; the npm client's offline logic
                             (:file "cli-test"))))   ; bin/shuttle's arguments, in the image
  ;; Each RUN signals an error on a failure: test-op ignores what PERFORM returns.
  :perform (test-op (o c)
             (dolist (gate '(:shuttle.self-test :shuttle.module-gate :shuttle.bundle-gate
                             :shuttle.semver-gate :shuttle.npm-gate :shuttle.cli-test))
               (uiop:symbol-call gate :run))))
