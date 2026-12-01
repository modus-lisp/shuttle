;;;; inspect/cli-test.lisp — the shuttle command's argument handling, in the image.
;;;;
;;;; Calls SHUTTLE.CLI:MAIN the way bin/shuttle does, minus the process.  No registry is
;;;; contacted: every case here returns before installing anything.

(defpackage #:shuttle.cli-test (:use #:cl) (:export #:run))
(in-package #:shuttle.cli-test)

(defun call (&rest args)
  "MAIN on ARGS => (values exit-code stdout stderr)."
  (let* ((err (make-string-output-stream))
         (code nil)
         (out (with-output-to-string (*standard-output*)
                (let ((*error-output* err)) (setf code (shuttle.cli:main args))))))
    (values code out (get-output-stream-string err))))

(defun run ()
  (let ((fails 0))
    (flet ((check (name ok) (format t "  ~:[FAIL~;ok  ~]  ~a~%" ok name) (unless ok (incf fails))))
      (format t "~&=== shuttle command ===~%")
      (dolist (flag '("--help" "-h" "help"))
        (multiple-value-bind (code out) (call flag)
          (check (format nil "~a: usage on stdout, exit 0" flag)
                 (and (eql code 0) (search "usage: shuttle" out)))))
      (multiple-value-bind (code out err) (call "frobnicate")
        (check "an unknown command: usage on stderr, exit 2"
               (and (eql code 2) (string= out "") (search "usage: shuttle" err))))
      (multiple-value-bind (code out err) (call)
        (check "no command: usage on stderr, exit 2"
               (and (eql code 2) (string= out "") (search "usage: shuttle" err))))
      (multiple-value-bind (code) (call "bundle")
        (check "bundle with no entry: exit 2" (eql code 2)))
      (multiple-value-bind (code out) (call "version")
        (check "version: exit 0" (and (eql code 0) (search "shuttle " out))))
      (multiple-value-bind (code out err) (call "minify" "/nonexistent/shuttle-cli-test.js")
        (check "a file that is not there: a message, not a backtrace, exit 1"
               (and (eql code 1) (string= out "") (search "shuttle" err)
                    (not (search "usage:" err))))))
    (when (plusp fails) (error "shuttle command: ~d failures" fails))
    t))
