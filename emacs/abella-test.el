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

(ert-deftest abella-test-indent-define-bodies ()
  "Clause bodies stay one level out from the head content."
  (with-temp-buffer
    (insert "Module M.\n\n"
            "  Define perm : nat -> nat -> prop by\n"
            "  ; perm nil nil\n"
            "  ; perm K L :=\n"
            "      exists Ki Li A,\n"
            "        adj Ki A K /\\\n"
            "        adj Li A L /\\\n"
            "        perm Ki Li.\n")
    (abella-mode)
    (goto-char (point-min))
    (let ((line-no 1)
          (want '((3 . 2) (4 . 2) (5 . 2) (6 . 6) (7 . 8) (8 . 8) (9 . 8))))
      (while (not (eobp))
        (when (assq line-no want)
          (should (= (abella--compute-indent) (cdr (assq line-no want))))
          (should (= (current-indentation) (cdr (assq line-no want)))))
        (setq line-no (1+ line-no))
        (forward-line 1))))
  (with-temp-buffer
    (insert "Define foo : nat -> prop by\n  ; foo Z :=\n")
    (abella-mode)
    (goto-char (point-max))
    (should (= (abella--compute-indent) 4)))
  (with-temp-buffer
    (insert "  Define perm : nat -> nat -> prop by\n"
            "  ; perm K L :=\n"
            "      exists Ki Li A,\n")
    (abella-mode)
    (goto-char (point-max))
    (should (= (abella--compute-indent) 8)))
  (with-temp-buffer
    (insert "  Define perm : nat -> nat -> prop by\n"
            "  ; perm K L :=\n"
            "      exists Ki Li A,\n"
            "        adj Ki A K /\\\n")
    (abella-mode)
    (goto-char (point-max))
    (should (= (abella--compute-indent) 8))))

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
              (should (string-match-p (regexp-quote abella--goal-sequent-separator) txt))
              (should (string-match-p (regexp-quote abella--goal-message-separator) txt))
              (should (string-match-p "Theorem foo : true\\." txt))))
          ;; Pre-formatted multi-line display overrides single-line goal.
          ;; ASCII separators from older helpers are normalized to rules.
          (let ((disp "H : true\n============================\n true ->\n true"))
            (abella--render-goal goal nil msgs nil disp)
            (with-current-buffer "*abella-goal*"
              (let ((txt (buffer-string)))
                (should (string-match-p "true ->\n true" txt))
                (should (string-match-p (regexp-quote abella--goal-sequent-separator) txt))
                (should-not (string-match-p "^=+$" txt))
                (should (string-match-p (regexp-quote abella--goal-message-separator) txt))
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
      (insert abella--goal-sequent-separator "\n concl\n\n")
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

(ert-deftest abella-test-stderr-separation ()
  "Diagnostic lines on helper stderr must not disrupt JSON protocol."
  (let* ((root (locate-dominating-file default-directory "dune-project"))
         (exe (expand-file-name "_build/default/bin/abella_emacs.exe" root)))
    (skip-unless (file-executable-p exe))
    (let ((wrapper (make-temp-file "abella-stderr-wrap-" nil ".sh")))
      (unwind-protect
          (progn
            (with-temp-file wrapper
              (insert "#!/bin/sh\n"
                      "printf 'ABELLA BUG at test.ml:1.0\\n"
                      "synthetic bug\\n"
                      "Please report this\\n' >&2\n"
                      "exec " (shell-quote-argument exe) " \"$@\"\n"))
            (set-file-modes wrapper #o755)
            (let ((abella-emacs-program wrapper))
              (with-temp-buffer
                (setq buffer-file-name (expand-file-name "stderr-test.thm" root))
                (insert "Theorem t : true.\nsearch.\n")
                (abella-mode)
                (abella-check-buffer)
                (abella-test--wait-idle)
                (should-not abella--busy)
                (should-not abella--in-flight)
                (should (= abella--tip (1- (abella--pos-to-byte (point-max)))))
                ;; Session remains usable without restarting.
                (abella-undo-prev)
                (abella-test--wait-idle)
                (should (< abella--tip (1- (abella--pos-to-byte (point-max)))))
                (abella-check-next)
                (abella-test--wait-idle)
                (should (= abella--tip (1- (abella--pos-to-byte (point-max))))))))
        (when (processp abella--process)
          (ignore-errors (delete-process abella--process)))
        (when (processp abella--stderr-process)
          (ignore-errors (delete-process abella--stderr-process)))
        (when (file-exists-p wrapper)
          (delete-file wrapper))))))

(ert-deftest abella-test-filter-ignores-non-json-line ()
  "A stray non-JSON line on stdout must not drop the in-flight request."
  (with-temp-buffer
    (insert "Theorem t : true.\n")
    (abella-mode)
    (let* ((fake-proc 'fake-proc)
           (abella--process fake-proc)
           (abella--line-buffer "")
           (abella--in-flight (list :buffer (current-buffer)
                                    :payload '((op . "check_all"))
                                    :callback nil))
           (abella--pending-queue nil))
      (setq abella--busy t)
      (abella--filter fake-proc
                      (concat "ABELLA BUG at x.ml:1.0\n"
                              "{\"status\":\"ok\",\"interrupted\":false,"
                              "\"tip\":17,\"skip_boundary\":0,\"steps\":[],"
                              "\"goal\":null,\"display\":null,\"outcome\":null,"
                              "\"messages\":[],\"error\":null}\n"))
      (should-not abella--busy)
      (should-not abella--in-flight)
      (should (= abella--tip 17)))))

(ert-deftest abella-test-goal-overlay-below-tip ()
  "Overlay uses `before-string' below the tip line, never `after-string'.
Typing at the tip end-of-line must land on the tip line itself."
  (let ((abella-goal-display-default 'overlay))
    (with-temp-buffer
      (insert "line1.\nline2.\nline3.\n")
      (abella-mode)
      ;; tip at end of line 1
      (goto-char (point-min)) (end-of-line)
      (setq abella--tip (abella--pos-to-byte (point))
            abella--active-buffer (current-buffer)
            abella--goal-hidden nil)
      (with-current-buffer (get-buffer-create "*abella-goal*")
        (abella-goal-mode)
        (let ((inhibit-read-only t)) (erase-buffer) (insert "H : true\n" abella--goal-sequent-separator "\n true\n")))
      (abella--goal-refresh-overlay (current-buffer))
      ;; anchored at start of next line, shown via before-string only
      (should (overlayp abella--goal-overlay))
      (should (null (overlay-get abella--goal-overlay 'after-string)))
      (should (stringp (overlay-get abella--goal-overlay 'before-string)))
      (should (= (overlay-start abella--goal-overlay)
                 (save-excursion (goto-char (point-min)) (forward-line 1) (point))))
      ;; typing at tip EOL lands on the tip line
      (goto-char (point-min)) (end-of-line)
      (insert "X")
      (should (string= (buffer-substring (line-beginning-position) (line-end-position))
                       "line1.X"))
      ;; tip on last line with trailing newline: anchor at eob (bol),
      ;; so only the top padding newline precedes the body
      (goto-char (point-max)) (skip-chars-backward "\n")
      (setq abella--tip (abella--pos-to-byte (point-max)))
      (abella--goal-refresh-overlay (current-buffer))
      (should (= (overlay-start abella--goal-overlay) (point-max)))
      (let ((bs (overlay-get abella--goal-overlay 'before-string)))
        (should (string-prefix-p "\n" bs))
        (should-not (string-prefix-p "\n\n" bs)))
      ;; no trailing newline: anchor at eob needs a leading newline
      ;; plus the top padding newline
      (erase-buffer)
      (insert "line1.\nlast.")
      (setq abella--tip (abella--pos-to-byte (point-max)))
      (abella--goal-refresh-overlay (current-buffer))
      (should (= (overlay-start abella--goal-overlay) (point-max)))
      (should (string-prefix-p "\n\n"
                               (overlay-get abella--goal-overlay
                                            'before-string)))))
  (when (get-buffer "*abella-goal*") (kill-buffer "*abella-goal*")))

(ert-deftest abella-test-goal-overlay-borders ()
  "Overlay goal shows faced text with top/bottom rules.
First newline carries the top face (overline), body the overlay
face, last newline the bottom face (underline)."
  (let ((abella-goal-display-default 'overlay))
    (with-temp-buffer
      (insert "line1.\nline2.\n")
      (abella-mode)
      (goto-char (point-min)) (end-of-line)
      (setq abella--tip (abella--pos-to-byte (point))
            abella--active-buffer (current-buffer)
            abella--goal-hidden nil)
      (with-current-buffer (get-buffer-create "*abella-goal*")
        (abella-goal-mode)
        (let ((inhibit-read-only t))
          (erase-buffer)
          (insert "H : foo\n" abella--goal-sequent-separator "\n concl\n")))
      (abella--goal-refresh-overlay (current-buffer))
      (let ((bs (overlay-get abella--goal-overlay 'before-string)))
        (should (stringp bs))
        (should (string-match-p "H : foo" bs))
        (cl-flet ((has-face-p (pos face)
                    (let ((f (get-text-property pos 'face bs)))
                      (and (listp f) (memq face f)))))
          ;; top padding newline
          (should (has-face-p 0 'abella-goal-overlay-top-face))
          ;; body text
          (should (has-face-p 1 'abella-goal-overlay-face))
          ;; bottom padding newline
          (should (has-face-p (1- (length bs))
                              'abella-goal-overlay-bottom-face))
          ;; every visual line extends its background to the edge
          (let ((pos 0))
            (while (< pos (length bs))
              (let ((f (get-text-property pos 'face bs)))
                (when f
                  (should (or (and (listp f)
                                   (member '(:extend t) f))
                              (face-attribute
                               (if (listp f) (car f) f)
                               :extend nil t)))))
              (setq pos (1+ pos)))))
        ;; top face defines an overline, bottom an underline
        (should (face-attribute 'abella-goal-overlay-top-face
                                :overline nil t))
        (should (face-attribute 'abella-goal-overlay-bottom-face
                                :underline nil t))
        ;; card background extends to window edge
        (should (face-attribute 'abella-goal-overlay-face
                                :extend nil t)))))
  (when (get-buffer "*abella-goal*") (kill-buffer "*abella-goal*")))

(ert-deftest abella-test-goal-overlay-face-pins-foreground ()
  "Goal overlay must not inherit the anchor's font-lock color.
`abella-goal-overlay-face' resolves its foreground via `default';
without that, virtual text anchored at a pink line (e.g. the `-'
bullet at rewrite.thm:147, painted `font-lock-function-name-face')
inherits pink instead of showing the default color."
  (let ((spec (get 'abella-goal-overlay-face 'face-defface-spec)))
    (should spec)
    (dolist (entry spec)
      (when (and (listp (car entry))
                 (assq 'class (car entry)))
        (should (eq (plist-get (cdr entry) :inherit) 'default))))))

(provide 'abella-test)
;;; abella-test.el ends here
