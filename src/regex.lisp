;;;; regex.lisp — RegExp's engine is comb's (the org's regex library, which began
;;;; as this file).  All shuttle adds is the error: comb signals a CL condition,
;;;; JavaScript wants a SyntaxError.
(in-package #:shuttle)

(defun regex-compile (source flags)
  "Compile a JS RegExp SOURCE string + FLAGS string into a compiled-regex.
   Throws a JS SyntaxError on invalid pattern/flags."
  (handler-case (comb:regex-compile source flags)
    (comb:regex-syntax-error (e)
      (js-throw (make-native-error
                 "SyntaxError"
                 (format nil "Invalid regular expression: ~a"
                         (comb:regex-syntax-error-message e)))))))
