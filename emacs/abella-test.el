;;; abella-test.el --- ERT tests for abella-mode -*- lexical-binding: t -*-

(require 'ert)
(require 'abella)

(defun abella-test--wait-idle (&optional timeout)
  "Wait until `abella--in-flight' and `abella--pending-queue' are empty."
  (let ((deadline (+ (float-time) (or timeout 5.0))))
    (while (and (or abella--in-flight abella--pending-queue)
                (< (float-time) deadline))
      (accept-process-output abella--process 0.05))))

(ert-deftest abella-test-utf8-offsets ()
  (with-temp-buffer
    (insert "% λ-tree\nTheorem t : true.\n")
    (abella-mode)
    (goto-char (point-min))
    (should (= (abella--pos-to-byte (point-min)) 0))
    ;; "λ" is 2 bytes in UTF-8, 1 char in Emacs.
    (let* ((after-lambda (byte-to-position (+ 4 1))) ; "% λ" = 4 bytes
           (off (abella--pos-to-byte after-lambda)))
      (should (= off 4))
      (should (= (abella--byte-to-pos off) after-lambda)))
    (let ((end-off (abella--pos-to-byte (point-max))))
      (should (= end-off (string-bytes (buffer-string))))
      (should (= (abella--byte-to-pos end-off) (point-max))))))

(ert-deftest abella-test-auto-rewind-and-overlays ()
  (with-temp-buffer
    (insert "Theorem t1 : true.\nsearch.\nTheorem t2 : true.\nsearch.\n")
    (abella-mode)
    (let ((abella--active-buffer (current-buffer)))
      ;; Simulate Phase 2 response: [0, 27) skipped, [27, 46) checked.
      (setq abella--skip-boundary 27
            abella--tip 46
            abella--steps '(((from . 0) (to . 18) (tip . 18) (skipped . t))
                            ((from . 19) (to . 26) (tip . 26) (skipped . t))
                            ((from . 27) (to . 45) (tip . 45) (skipped . :json-false))))
      (abella--update-overlays)
      (should (eq (overlay-get abella--skipped-overlay 'face) 'abella-skipped-face))
      (should (eq (overlay-get abella--checked-overlay 'face) 'abella-checked-face))
      (should (= (overlay-start abella--skipped-overlay) (point-min)))
      (should (= (overlay-end abella--skipped-overlay) (abella--byte-to-pos 27)))
      (should (= (overlay-start abella--checked-overlay) (abella--byte-to-pos 27)))
      (should (= (overlay-end abella--checked-overlay) (abella--byte-to-pos 46)))
      ;; Edit at/after tip is a no-op.
      (goto-char (abella--byte-to-pos 46))
      (insert " ")
      (should (= abella--tip 46))
      (should (= abella--skip-boundary 27))
      ;; Edit in [skip_boundary, tip) rewinds within checked zone.
      (goto-char (abella--byte-to-pos 30))
      (insert " ")
      (should (= abella--skip-boundary 27))
      (should (= abella--tip 26))
      ;; Edit in [0, skip_boundary) retracts whole buffer.
      (goto-char (abella--byte-to-pos 5))
      (insert " ")
      (should (= abella--tip 0))
      (should (= abella--skip-boundary 0)))))

(ert-deftest abella-test-live-helper ()
  (let* ((root (locate-dominating-file default-directory "dune-project"))
         (exe (expand-file-name "_build/default/bin/abella_emacs.exe" root)))
    (skip-unless (file-executable-p exe))
    (let ((abella-emacs-program exe))
      (unwind-protect
          (with-temp-buffer
            (setq buffer-file-name (expand-file-name "live-test.thm" root))
            (insert "Theorem t1 : true.\nsearch.\nTheorem t2 : true -> true.\nintros.\nsearch.\n")
            (abella-mode)
            ;; Check to inside t2 (skip-to-target)
            (goto-char (point-max))
            (forward-line -1)
            (abella-check-to-cursor)
            (abella-test--wait-idle)
            (should (> abella--skip-boundary 0))
            (should (> abella--tip abella--skip-boundary))
            ;; Check next finishes t2
            (abella-check-next)
            (abella-test--wait-idle)
            (should (= abella--tip (1- (abella--pos-to-byte (point-max)))))
            ;; Undo prev steps back
            (let ((full-tip abella--tip))
              (abella-undo-prev)
              (abella-test--wait-idle)
              (should (< abella--tip full-tip)))
            ;; Error recovery
            (abella-reset)
            (abella-test--wait-idle)
            (erase-buffer)
            (insert "Theorem bad : true.\napply nope.\n")
            (abella-check-buffer)
            (abella-test--wait-idle)
            (should (overlayp abella--error-overlay))
            (should (= abella--tip 20)))
        (when (processp abella--process)
          (ignore-errors (delete-process abella--process)))))))

(ert-deftest abella-test-indent-hh-meta ()
  (let* ((root (locate-dominating-file default-directory "dune-project"))
         (hh (expand-file-name "examples/logic/hh_meta.thm" root)))
    (skip-unless (file-readable-p hh))
    (with-temp-buffer
      (insert-file-contents hh)
      (abella-mode)
      (goto-char (point-min))
      (let ((line-no 1))
        (while (not (eobp))
          (unless (looking-at-p "^[ \t]*$")
            (let ((orig (current-indentation))
                  (computed (abella--compute-indent)))
              (if (= line-no 105)
                  (should (<= (abs (- orig computed)) 1))
                (should (equal (list line-no orig) (list line-no computed))))))
          (setq line-no (1+ line-no))
          (forward-line 1))))))

(ert-deftest abella-test-non-bulleted-preserved ()
  (with-temp-buffer
    (insert "Theorem t : true /\\ true.\nsplit.\n  search.\n  search.\n")
    (abella-mode)
    (goto-char (point-min))
    (forward-line 2)
    (should (= (abella--compute-indent) 2))))

(ert-deftest abella-test-unified-goal-buffer ()
  (unwind-protect
      (progn
        (when (get-buffer "*abella-messages*")
          (kill-buffer "*abella-messages*"))
        ;; Mid-proof goal + appended message
        (let ((goal '((name . "1")
                      (vars . [])
                      (hyps . [["H" "true"]])
                      (goal . "true")
                      (more . 0)))
              (msgs '(((severity . "info") (message . "Theorem foo : true.")))))
          (abella--render-goal goal nil msgs nil)
          (with-current-buffer "*abella-goal*"
            (let ((txt (buffer-string)))
              (should (string-match-p "H : true" txt))
              (should (string-match-p "============================" txt))
              (should (string-match-p "----------------------------" txt))
              (should (string-match-p "Theorem foo : true\\." txt))))
          ;; Pre-formatted multi-line display overrides single-line goal
          (let ((disp "H : true\n============================\n true ->\n true"))
            (abella--render-goal goal nil msgs nil disp)
            (with-current-buffer "*abella-goal*"
              (let ((txt (buffer-string)))
                (should (string-match-p "true ->\n true" txt))
                (should (string-match-p "----------------------------" txt))
                (should (string-match-p "Theorem foo : true\\." txt))))))
        ;; Top-level message without goal (no "No proof in progress.")
        (abella--render-goal nil nil '(((severity . "info") (message . "Query result"))) nil)
        (with-current-buffer "*abella-goal*"
          (let ((txt (buffer-string)))
            (should (string-match-p "Query result" txt))
            (should-not (string-match-p "No proof in progress" txt))))
        (should-not (get-buffer "*abella-messages*")))
    (when (get-buffer "*abella-goal*")
      (kill-buffer "*abella-goal*"))))

(ert-deftest abella-test-reset-buries-goal ()
  (unwind-protect
      (let ((goal '((name . "1")
                    (vars . [])
                    (hyps . [["H" "true"]])
                    (goal . "true")
                    (more . 0))))
        (abella--render-goal goal nil nil nil)
        (should (buffer-live-p (get-buffer "*abella-goal*")))
        (abella--bury-goal-buffer)
        (should (buffer-live-p (get-buffer "*abella-goal*")))
        (with-temp-buffer
          (abella-mode)
          (abella-reset)
          (should (= abella--tip 0))
          (should (buffer-live-p (get-buffer "*abella-goal*")))))
    (when (get-buffer "*abella-goal*")
      (kill-buffer "*abella-goal*"))))

(ert-deftest abella-test-goal-fold-main-only ()
  "Folding fits the main conclusion; other subgoals may overflow."
  (with-temp-buffer
    (abella-goal-mode)
    (let ((inhibit-read-only t))
      (erase-buffer)
      (insert "Subgoal 1:\n\n")
      (dotimes (i 3)
        (let ((beg (point)))
          (insert (format "H%d : hyp%d\n" (1+ i) (1+ i)))
          (put-text-property beg (point) 'abella-goal-hyp t)))
      (insert "============================\n concl\n\n")
      (insert "Subgoal 2 is:\n foo\n\nSubgoal 3 is:\n bar\n\n")
      (insert "2 other subgoals.\n"))
    (let ((needed (count-lines (point-min) (abella--goal-main-end)))
          (total (count-lines (point-min) (point-max))))
      ;; Main conclusion is shorter than the whole buffer.
      (should (< needed total))
      ;; When the main part fits, trailing subgoals must not force a fold.
      (should (= (abella--goal-fold-to-height needed) 0))
      ;; When the main part overflows, fold just enough for it.
      (should (= (abella--goal-fold-to-height (- needed 1)) 2)))))

(provide 'abella-test)
;;; abella-test.el ends here
