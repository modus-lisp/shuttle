;;;; inspect/gates.lisp — one package per gate, for shuttle/test.
;;;;
;;;; Each gate was a script that ran IN the SHUTTLE package, in a process of its own, and used
;;;; shuttle's internals freely.  Loaded together into one image they would collide: two gates
;;;; define OK with different counters, and SHUTTLE already has a function called RUN.  So each
;;;; gate gets its own package that sees every symbol SHUTTLE sees, with the gate's own names
;;;; shadowed so that its definitions never land in SHUTTLE.

(defpackage #:shuttle.gates (:use #:cl) (:export #:define-gate))
(in-package #:shuttle.gates)

(defmacro define-gate (name &rest own)
  "Make package NAME: CL, every symbol accessible in SHUTTLE, and RUN plus OWN shadowed."
  `(eval-when (:compile-toplevel :load-toplevel :execute)
     (defpackage ,name (:use #:cl) (:shadow #:run ,@own) (:export #:run))
     (let ((p (find-package ',name)))
       (do-symbols (s '#:shuttle)
         (unless (nth-value 1 (find-symbol (symbol-name s) p))
           (import s p))))))
