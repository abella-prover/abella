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
        (let ((inhibit-read-only t)) (erase-buffer) (insert "H : true\n============================\n true\n")))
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
      ;; tip on last line with trailing newline: anchor at eob, no pad
      (goto-char (point-max)) (skip-chars-backward "\n")
      (setq abella--tip (abella--pos-to-byte (point-max)))
      (abella--goal-refresh-overlay (current-buffer))
      (should (= (overlay-start abella--goal-overlay) (point-max)))
      (should-not (string-prefix-p "\n"
                                   (overlay-get abella--goal-overlay
                                                'before-string)))
      ;; no trailing newline: anchor at eob needs a leading newline
      (erase-buffer)
      (insert "line1.\nlast.")
      (setq abella--tip (abella--pos-to-byte (point-max)))
      (abella--goal-refresh-overlay (current-buffer))
      (should (= (overlay-start abella--goal-overlay) (point-max)))
      (should (string-prefix-p "\n"
                               (overlay-get abella--goal-overlay
                                            'before-string)))))
  (when (get-buffer "*abella-goal*") (kill-buffer "*abella-goal*")))

(ert-deftest abella-test-goal-svg-image ()
  "SVG goal box derives colors and geometry instead of guessing."
  (skip-unless (and (fboundp 'svg-create)
                    (image-type-available-p 'svg)))
  (let ((colors (abella--goal-svg-colors)))
    (should (and (stringp (car colors)) (stringp (cadr colors))))
    (should (stringp (abella--goal-svg-family))))
  (let ((abella-goal-overlay-svg-border nil))
    (should (null (abella--goal-svg-image "H : true\n"))))
  (let ((abella-goal-overlay-svg-border t))
    (let ((img (abella--goal-svg-image "Variables: X\nH : foo\n")))
      (should (eq (car-safe img) 'image))
      (with-temp-buffer
        (insert (plist-get (cdr img) :data))
        (goto-char (point-min))
        (should (search-forward "<rect" nil t))
        (should (search-forward "rx=\"6\"" nil t))
        (should (= (how-many "<text") 2))
        ;; attribute must be camelCase or renderers ignore it
        (goto-char (point-min))
        (should (search-forward "textLength" nil t))))))

(ert-deftest abella-test-goal-svg-scale ()
  "SVG geometry must budget room per column (no clipped line ends)."
  (let ((geo (abella--goal-svg-scale 10)))
    (should (< (nth 0 geo) 20))   ; font smaller than buffer line height
    (should (>= (nth 1 geo) 0.8)) ; pixels per column, not ~0.7
    (should (> (nth 2 geo) (nth 0 geo))))
  (skip-unless (and (fboundp 'svg-create)
                    (image-type-available-p 'svg)))
  (cl-letf (((symbol-function 'frame-char-width)
             (lambda (&optional _f) 10))
            ((symbol-function 'string-pixel-width)
             (lambda (s) (* (string-width s) 10))))
    (let* ((abella-goal-overlay-svg-border t)
           (img (abella--goal-svg-image "ab\ncdef\n")))
      (should (eq (car-safe img) 'image))
      (with-temp-buffer
        (insert (plist-get (cdr img) :data))
        (goto-char (point-min))
        (should (re-search-forward "width=\"\\([0-9]+\\)\"" nil t))
        ;; 4 columns ("cdef"); box must budget >= 0.8*10px each.
        (should (>= (/ (- (string-to-number (match-string 1)) 18.0) 4)
                    8.0))))))

(ert-deftest abella-test-goal-svg-ligature-robust ()
  "SVG widths survive ligature shaping divergence.
If the whole string measures narrow (composed `->') but the
characters are wide, the box must use the wide sum."
  (skip-unless (fboundp 'string-pixel-width))
  (cl-letf (((symbol-function 'string-pixel-width)
             (lambda (s)
               ;; simulate a composed `->' ligature: whole string
               ;; narrow, single characters full width
               (if (and (> (length s) 1) (string-match-p "->" s))
                   25
                 (* (length s) 10)))))
    (should (= (abella--goal-svg-line-px "a->b" 10 1.0) 40.0))
    (should (= (abella--goal-svg-line-px "ab" 10 1.0) 20.0))))

(provide 'abella-test)
;;; abella-test.el ends here
