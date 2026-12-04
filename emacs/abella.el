;;; abella.el --- Bespoke interactive mode for Abella -*- lexical-binding: t -*-

;; Copyright (C) 2026 Inria (Institut National de Recherche
;;                         en Informatique et en Automatique)

;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:

;; Bespoke major mode for Abella (.thm and .thmod) files, replicating the
;; Abella Web checking model on the local file system via the stateful
;; `abella_emacs' JSON-line helper.

;;; Code:

(require 'prog-mode)
(require 'json)
(require 'cl-lib)
(require 'svg nil t)

(eval-and-compile
  (let ((dir (file-name-directory (or load-file-name
                                      buffer-file-name
                                      byte-compile-current-file))))
    (if dir
        (require 'abella-syntax (expand-file-name "abella-syntax" dir))
      (require 'abella-syntax))))

;;;; Customization and faces

(defgroup abella nil
  "Interactive theorem proving with Abella."
  :group 'languages)

(defcustom abella-emacs-program "abella_emacs"
  "Executable name or path for the `abella_emacs' helper process."
  :type 'string
  :group 'abella)

(defun abella--set-and-reset (sym val)
  "Set SYM to VAL and reset any active Abella session."
  (set-default sym val)
  (when (fboundp 'abella-reset)
    (ignore-errors (abella-reset))))

(defcustom abella-strict nil
  "When non-nil, treat stratification warnings as errors."
  :type 'boolean
  :set #'abella--set-and-reset
  :group 'abella)

(defcustom abella-name-mode 'relaxed
  "Hypothesis naming discipline (`relaxed', `warn', or `strict')."
  :type '(choice (const relaxed)
                 (const warn)
                 (const strict))
  :set #'abella--set-and-reset
  :group 'abella)

(defcustom abella-goal-auto-fit t
  "When non-nil, automatically fold the goal buffer to fit its window.
Folding hides a leading block of hypotheses, just enough so the
conclusion of the main subgoal below the `============================'
line fits in the viewport.  Other subgoals and messages may still
extend past the bottom edge.  Use `abella-goal-fit' to fold manually
and `abella-goal-show-all' to reveal everything.  A manual reveal
lasts until the goal text changes."
  :type 'boolean
  :group 'abella)

(defcustom abella-goal-display-default 'window
  "Default goal display for `abella-mode' buffers.
`window' shows `*abella-goal*' in a separate window;
`overlay' shows the main subgoal as virtual text below the
checked tip.  New `abella-mode' buffers initialize their
buffer-local `abella-goal-display' from this value."
  :type '(choice (const window) (const overlay))
  :group 'abella)

(defcustom abella-goal-display 'window
  "Where to display the current goal in this buffer.
`window' shows `*abella-goal*' in a separate window.
`overlay' shows the main subgoal as virtual text below the
checked tip and never pops the goal window.  Becomes
buffer-local when set; new buffers initialize from
`abella-goal-display-default'.  Use `abella-goal-swap-display'
to swap modes mid-proof."
  :type '(choice (const window) (const overlay))
  :group 'abella)
(make-variable-buffer-local 'abella-goal-display)

(defcustom abella-goal-overlay-svg-border t
  "When non-nil, draw the overlay goal inside an SVG rounded box.
Colors come from the overlay and default faces; geometry from the
frame metrics and the goal text size.  Falls back to plain faced
text when SVG images are unavailable."
  :type 'boolean
  :group 'abella)

(defface abella-checked-face
  '((((class color) (background light)) :background "#e6f4ea")
    (((class color) (background dark))  :background "#1a3324")
    (t :inverse-video t))
  "Face for the checked prefix [skip_boundary, tip)."
  :group 'abella)

(defface abella-skipped-face
  '((((class color) (background light)) :background "#e8eef7")
    (((class color) (background dark))  :background "#1d2838")
    (t :underline t))
  "Face for the skipped prefix [0, skip_boundary)."
  :group 'abella)

(defface abella-error-face
  '((((class color) (background light)) :background "#fce8e6" :underline (:color "#d93025" :style wave))
    (((class color) (background dark))  :background "#3c1e1e" :underline (:color "#f28b82" :style wave))
    (t :underline t))
  "Face for the failing command range."
  :group 'abella)

(defface abella-goal-overlay-face
  '((((class color) (background light)) :background "#f6f8fc")
    (((class color) (background dark)) :background "#1c2433")
    (t :inherit shadow))
  "Face for the overlay goal display below the tip."
  :group 'abella)

;;;; Helper process state (one active entry buffer at a time)

(defvar abella--process nil)
(defvar abella--stderr-process nil)
(defvar abella--active-buffer nil)
(defvar abella--in-flight nil)
(defvar abella--pending-queue nil)
(defvar abella--line-buffer "")
(defvar abella--stderr-line-buffer "")
(defvar abella--last-goal-width nil)

;;;; Buffer-local state

(defvar-local abella--tip 0)
(defvar-local abella--skip-boundary 0)
(defvar-local abella--steps nil)
(defvar-local abella--checked-overlay nil)
(defvar-local abella--skipped-overlay nil)
(defvar-local abella--error-overlay nil)
(defvar-local abella--busy nil)
(defvar-local abella--internal-edit nil)
(defvar-local abella--goal-fold-overlays nil
  "Fold overlays currently active in the `*abella-goal*' buffer.")
(defvar-local abella--goal-manual-show-all nil
  "Non-nil if the user revealed folds; keep revealed until text changes.")
(defvar-local abella--goal-last-text nil
  "Goal buffer text at the last render, to spot repeated displays.")
(defvar-local abella--goal-overlay nil
  "Inline overlay showing the goal below the tip in overlay mode.")
(defvar-local abella--goal-hidden nil
  "Non-nil if the user hid the goal display with `abella-goal-hide'.")

(defun abella--goal-display-mode (&optional buf)
  "Return the goal display mode (`window' or `overlay') for BUF.
BUF defaults to the current buffer when in `abella-mode', else
`abella--active-buffer'.  Falls back to the global value when no
live buffer applies."
  (let ((b (or (and (buffer-live-p buf) buf)
               (and (derived-mode-p 'abella-mode) (current-buffer))
               (and (buffer-live-p abella--active-buffer)
                    abella--active-buffer))))
    (if (buffer-live-p b)
        (with-current-buffer b abella-goal-display)
      abella-goal-display)))

;;;; UTF-8 byte/position conversions

(defun abella--pos-to-byte (pos)
  "Convert 1-based Emacs buffer POS to 0-based UTF-8 byte offset."
  (max 0 (- (position-bytes pos) 1)))

(defun abella--byte-to-pos (offset)
  "Convert 0-based UTF-8 byte OFFSET to 1-based Emacs buffer position."
  (let ((p (byte-to-position (+ offset 1))))
    (if p
        (max (point-min) (min (point-max) p))
      (if (<= offset 0) (point-min) (point-max)))))

;;;; Overlay management

(defun abella--ensure-overlays ()
  "Ensure buffer-local overlays exist."
  (unless (overlayp abella--skipped-overlay)
    (setq abella--skipped-overlay (make-overlay (point-min) (point-min)))
    (overlay-put abella--skipped-overlay 'face 'abella-skipped-face)
    (overlay-put abella--skipped-overlay 'evaporate nil))
  (unless (overlayp abella--checked-overlay)
    (setq abella--checked-overlay (make-overlay (point-min) (point-min)))
    (overlay-put abella--checked-overlay 'face 'abella-checked-face)
    (overlay-put abella--checked-overlay 'evaporate nil)))

(defun abella--update-overlays ()
  "Update skipped and checked overlays for current tip and skip boundary."
  (abella--ensure-overlays)
  (let ((skip-pos (abella--byte-to-pos abella--skip-boundary))
        (tip-pos (abella--byte-to-pos abella--tip)))
    (if (> abella--skip-boundary 0)
        (move-overlay abella--skipped-overlay (point-min) skip-pos)
      (move-overlay abella--skipped-overlay (point-min) (point-min)))
    (if (> tip-pos skip-pos)
        (move-overlay abella--checked-overlay skip-pos tip-pos)
      (move-overlay abella--checked-overlay (point-min) (point-min))))
  (abella--goal-move-overlay-to-tip))

(defun abella--set-error-overlay (from-off to-off)
  "Highlight error range [FROM-OFF, TO-OFF)."
  (let ((p1 (abella--byte-to-pos from-off))
        (p2 (abella--byte-to-pos to-off)))
    (when (= p1 p2)
      (setq p2 (min (point-max) (1+ p1))))
    (if (overlayp abella--error-overlay)
        (move-overlay abella--error-overlay p1 p2)
      (setq abella--error-overlay (make-overlay p1 p2))
      (overlay-put abella--error-overlay 'face 'abella-error-face))))

(defun abella--clear-error-overlay ()
  "Remove any active error overlay."
  (when (overlayp abella--error-overlay)
    (delete-overlay abella--error-overlay)
    (setq abella--error-overlay nil)))

(defun abella--reset-buffer-state ()
  "Reset local checking state and overlays in current buffer."
  (setq abella--tip 0
        abella--skip-boundary 0
        abella--steps nil
        abella--busy nil)
  (abella--clear-error-overlay)
  (abella--goal-clear-overlay-text)
  (when (overlayp abella--skipped-overlay)
    (move-overlay abella--skipped-overlay (point-min) (point-min)))
  (when (overlayp abella--checked-overlay)
    (move-overlay abella--checked-overlay (point-min) (point-min))))

;;;; Goal and messages buffers

(defun abella--goal-clear-folds ()
  "Remove goal fold overlays in the current buffer."
  (dolist (ov abella--goal-fold-overlays)
    (when (overlayp ov)
      (delete-overlay ov)))
  (setq abella--goal-fold-overlays nil))

(defun abella--goal-hyp-bols ()
  "Return line beginnings of hypotheses marked `abella-goal-hyp'."
  (let (bols)
    (save-excursion
      (goto-char (point-min))
      (while (< (point) (point-max))
        (when (get-text-property (point) 'abella-goal-hyp)
          (push (point) bols))
        (forward-line 1)))
    (nreverse bols)))

(defun abella--goal-mark-display-hyps ()
  "Mark hypothesis lines in a preformatted goal display.
The live helper sends a preformatted DISPLAY string, so there
are no per-hypothesis markers.  Find the `====' separator and
mark the non-blank, non-header lines above it as hypotheses so
folding can hide a leading block of them."
  (save-excursion
    (goto-char (point-min))
    (when (re-search-forward "^=+\\s-*$" nil t)
      (let ((sep-beg (line-beginning-position)))
        (goto-char (point-min))
        (while (< (point) sep-beg)
          (let ((bol (point))
                (eol (line-end-position)))
            (unless (or (get-text-property bol 'abella-goal-hyp)
                        (save-excursion
                          (goto-char bol)
                          (looking-at-p
                           "\\s-*$\\|^Subgoal \\|^Variables:")))
              (put-text-property bol eol 'abella-goal-hyp t)))
          (forward-line 1))))))

(defun abella--goal-make-fold (start end count)
  "Hide [START, END) in the goal buffer, showing COUNT as folded."
  (add-to-invisibility-spec 'abella-goal-fold)
  (let ((ov (make-overlay start end)))
    (overlay-put ov 'invisible 'abella-goal-fold)
    (overlay-put ov 'evaporate t)
    (overlay-put ov 'isearch-open-invisible #'delete-overlay)
    (overlay-put ov 'before-string
                 (propertize
                  (format "  ... [%d %s folded] ...\n" count
                          (if (= count 1)
                              "hypothesis" "hypotheses"))
                  'face 'shadow))
    (push ov abella--goal-fold-overlays)))

(defun abella--goal-main-end ()
  "Return the end position of the main subgoal conclusion.
The conclusion starts on the line after the `====' separator and
runs until the first blank line, other-subgoal header, or messages
separator.  Anything after that may extend past the window edge
without triggering folds."
  (save-excursion
    (goto-char (point-min))
    (if (not (re-search-forward "^=+\\s-*$" nil t))
        (point-max)
      (forward-line 1)
      (let ((end nil))
        (while (and (not end) (< (point) (point-max)))
          (cond
           ((looking-at-p "\\s-*$")
            (setq end (point)))
           ((looking-at-p "^Subgoal .*is:\\s-*$")
            (setq end (point)))
           ((looking-at-p "^Subgoal ")
            (setq end (point)))
           ((looking-at-p "^[0-9]+ other subgoals?\\.\\s-*$")
            (setq end (point)))
           ((looking-at-p "^(")
            (setq end (point)))
           ((looking-at-p "^-+\\s-*$")
            (setq end (point)))
           (t
            (forward-line 1))))
        (or end (point-max))))))

(defun abella--goal-fold-to-height (height)
  "Fold hypotheses from the top so the main conclusion fits in HEIGHT lines.
Only lines through `abella--goal-main-end' must fit; remaining
subgoals and messages may overflow past the bottom edge.
Hides a leading block, just enough for `count-lines' to fit.
Returns the number of folded hypotheses, or 0 when no fold."
  (abella--goal-clear-folds)
  (let ((bols (abella--goal-hyp-bols)))
    (let ((n (length bols)))
      (if (or (<= n 0) (not (integerp height)) (<= height 0))
          0
        (let ((needed (count-lines (point-min) (abella--goal-main-end))))
          (if (<= needed height)
              0
            (let* ((hidden (min n (+ (- needed height) 1)))
                   (start (car bols))
                   (after-last
                    (if (>= hidden n)
                        (save-excursion
                          (goto-char (car (last bols)))
                          (forward-line 1)
                          (point))
                      (nth hidden bols))))
              (when (> hidden 0)
                (abella--goal-make-fold start after-last hidden))
              hidden)))))))

(defun abella--goal-overlay-width-for (buf)
  "Return format width for overlay display of BUF."
  (let ((fc (if (buffer-live-p buf)
                (buffer-local-value 'fill-column buf)
              (default-value 'fill-column))))
    (max 20 fc)))

(defun abella--goal-width (&optional buf)
  "Return target column width for goal display.
In overlay mode, `fill-column'; otherwise window-based."
  (if (eq (abella--goal-display-mode buf) 'overlay)
      (abella--goal-overlay-width-for
       (or buf abella--active-buffer (current-buffer)))
    (let ((win (get-buffer-window "*abella-goal*" t)))
      (if (window-live-p win)
          (max 20 (- (window-body-width win) 1))
        (let ((cur-w (window-body-width)))
          (if (and (integerp split-width-threshold)
                   (>= cur-w split-width-threshold))
              (max 20 (- (/ cur-w 2) 2))
            (max 20 (- cur-w 1))))))))

;;;; Inline goal overlay (abella-goal-display 'overlay)

(defun abella--goal-svg-pick (value fallback)
  "Return VALUE when it names a usable color, else FALLBACK."
  (if (and (stringp value)
           (not (string-prefix-p "unspecified" value)))
      value
    fallback))

(defun abella--goal-svg-colors ()
  "Return a (BACKGROUND FOREGROUND) list for the goal SVG box.
Background comes from `abella-goal-overlay-face'; foreground uses
the full default foreground (not the dimmed shadow gray) so text
stays readable on the tinted background."
  (let ((dark (eq (frame-parameter nil 'background-mode) 'dark)))
    (list (abella--goal-svg-pick
           (face-background 'abella-goal-overlay-face nil t)
           (if dark "#1c2433" "#f6f8fc"))
          (abella--goal-svg-pick
           (or (face-foreground 'abella-goal-overlay-face nil t)
               (face-foreground 'default nil t))
           (if dark "#e8e8e8" "#2b2b2b")))))

(defun abella--goal-svg-family ()
  "Return the monospace font family for goal SVG text."
  (let ((f (face-attribute 'default :family nil t)))
    (if (and (stringp f)
             (not (member f '("default" "unspecified"))))
        f
      "monospace")))

(defun abella--goal-svg-font-px (cw)
  "Pixel size of the buffer font.
From the default face when known, else CW/0.6 (the monospace
advance ratio).  The 0.6 ratio is only a fallback; real advances
are measured per line."
  (let ((size (ignore-errors
                (font-get (face-attribute 'default :font nil t) :size))))
    (if (and (numberp size) (> size 0))
        (float size)
      (max 1.0 (/ (float (max 1 cw)) 0.6)))))

(defun abella--goal-svg-scale (cw)
  "Derive SVG font geometry from buffer character width CW.
Return a list (FONT-SIZE SCALE LINE-HEIGHT).  The SVG font is
drawn a bit smaller than buffer text."
  (let* ((font-px (abella--goal-svg-font-px cw))
         (fs (max 9 (round (* font-px 0.85))))
         (scale (/ (float fs) font-px)))
    (list fs scale (max (+ fs 3) (round (* fs 1.25))))))

(defun abella--goal-svg-line-px (line cw scale)
  "Scaled pixel width of LINE, robust to ligature shaping.
Return the larger of the whole-string measurement (which may
apply ligatures, e.g. Fira Code turning `->' into one arrow) and
the sum of single-character measurements (which cannot ligate),
so the box fits however the SVG renderer shapes the text."
  (let ((whole (and (fboundp 'string-pixel-width)
                    (ignore-errors (string-pixel-width line))))
        (chars (and (fboundp 'string-pixel-width)
                    (ignore-errors
                      (mapcar (lambda (c)
                               (string-pixel-width (char-to-string c)))
                             (string-to-list line))))))
    (unless (and (numberp whole) (> whole 0))
      (setq whole (* (string-width line) cw)))
    (when (and chars (cl-every #'numberp chars))
      (setq whole (max whole (apply #'+ chars))))
    (* whole scale)))

(defun abella--goal-svg-measure (lines cw scale)
  "Return (WIDTHS . MAXW) for LINES at SCALE.
WIDTHS parallels LINES; MAXW adds a small margin for
renderer rounding so text never touches the border."
  (let ((widths (mapcar (lambda (s)
                          (abella--goal-svg-line-px s cw scale))
                        lines)))
    (cons widths (+ 4 (* 0.01 (apply #'max 0 widths))
                    (apply #'max 0 widths)))))

(defun abella--goal-svg-image (text)
  "Build an SVG image showing TEXT in a subtly rounded box.
Geometry comes from the frame character metrics and the size of
TEXT; colors come from `abella--goal-svg-colors'.  Lines longer
than the window are truncated.  Return the image, or nil when SVG
images are unavailable or disabled."
  (when (and abella-goal-overlay-svg-border
             (fboundp 'svg-create)
             (fboundp 'svg-image)
             (image-type-available-p 'svg))
    (let* ((lines (split-string (string-trim-right text) "\n"))
           (n (max 1 (length lines)))
           (cw (max 1 (or (ignore-errors (frame-char-width)) 8)))
           (family (abella--goal-svg-family))
           (colors (abella--goal-svg-colors))
           (bg (car colors))
           (fg (cadr colors))
           (geo (abella--goal-svg-scale cw))
           (fs (nth 0 geo))
           (scale (nth 1 geo))
           (lh (nth 2 geo))
           (ascent (round (* fs 0.9)))
           (ecw (* (float cw) scale))
           (pad-x (max 4 (round ecw)))
           (pad-y (max 4 (round (* lh 0.25))))
           (win-px (ignore-errors (window-body-width nil t)))
           (margin (+ (* 2 pad-x) (* 2 cw) 2)))
      ;; Truncate until the measured width fits the window.
      (let* ((measured (abella--goal-svg-measure lines cw scale))
             (widths (car measured))
             (text-w (cdr measured))
             (allowed (and (integerp win-px) (> win-px 0)
                           (- win-px margin)))
             (budget nil)
             (guard 0))
        (when (and allowed (> text-w allowed))
          (setq budget (max 20 (floor (/ (float allowed) ecw)))))
        (while (and allowed (> text-w allowed) budget (> budget 20)
                    (< guard 200))
          (setq lines (mapcar (lambda (s)
                                (truncate-string-to-width s budget 0 ?\s "…"))
                              lines))
          (setq measured (abella--goal-svg-measure lines cw scale)
                widths (car measured)
                text-w (cdr measured)
                budget (1- budget)
                guard (1+ guard)))
        (let ((w (+ (round text-w) (* 2 pad-x) 2))
              (h (+ pad-y (* n lh) pad-y)))
          (let ((svg (svg-create w h)))
            (svg-rectangle svg 0.5 0.5 (1- w) (1- h)
                           :fill bg :stroke fg :stroke-opacity 0.28
                           :stroke-width 1 :rx 6)
            (dotimes (i n)
              (svg-text svg (nth i lines)
                        :x pad-x :y (+ pad-y ascent (* i lh))
                        :fill fg :font-family family :font-size fs
                        :textLength (/ (round (* (nth i widths) 10.0)) 10.0)
                        :lengthAdjust "spacing"))
            (svg-image svg)))))))

(defun abella--goal-overlay-anchor ()
  "Return buffer position for the inline goal overlay.
This is the beginning of the line after the tip line, or
`point-max' when the tip is on the last line.  The overlay uses
a `before-string' here so point's cursor and insertions stay
visually where they belong: an `after-string' at the tip would
render point's cursor after the virtual text while insertions
still go to the tip line."
  (save-excursion
    (goto-char (abella--byte-to-pos abella--tip))
    (forward-line 1)
    (point)))

(defun abella--goal-ensure-overlay ()
  "Ensure the inline goal overlay exists and return it."
  (unless (overlayp abella--goal-overlay)
    (setq abella--goal-overlay (make-overlay (point-min) (point-min)))
    (overlay-put abella--goal-overlay 'evaporate nil))
  abella--goal-overlay)

(defun abella--goal-move-overlay-to-tip ()
  "Move the inline goal overlay below the tip line."
  (when (overlayp abella--goal-overlay)
    (let ((pos (abella--goal-overlay-anchor)))
      (move-overlay abella--goal-overlay pos pos))))

(defun abella--goal-clear-overlay-text ()
  "Remove virtual text from the inline goal overlay."
  (when (overlayp abella--goal-overlay)
    (overlay-put abella--goal-overlay 'after-string nil)
    (overlay-put abella--goal-overlay 'before-string nil)))

(defun abella--goal-overlay-main-text ()
  "Return main-subgoal-only text from the `*abella-goal*' buffer.
Return nil when there is no goal or outcome text to show."
  (save-excursion
    (goto-char (point-min))
    (let ((trimmed (string-trim (buffer-string))))
      (when (and (not (string-empty-p trimmed))
                 (not (string= trimmed "No proof in progress.")))
        (buffer-substring-no-properties
         (point-min) (abella--goal-main-end))))))

(defun abella--goal-refresh-overlay (entry-buf)
  "Refresh the inline overlay in ENTRY-BUF from `*abella-goal*'."
  (when (buffer-live-p entry-buf)
    (with-current-buffer entry-buf
      (if (or abella--goal-hidden
              (not (eq (abella--goal-display-mode) 'overlay)))
          (abella--goal-clear-overlay-text)
        (let ((gbuf (get-buffer "*abella-goal*")))
          (if (not (buffer-live-p gbuf))
              (abella--goal-clear-overlay-text)
            (let ((text (with-current-buffer gbuf
                          (abella--goal-overlay-main-text))))
              (if (or (null text)
                       (string-empty-p (string-trim text)))
                  (abella--goal-clear-overlay-text)
                (abella--goal-ensure-overlay)
                (let* ((anchor (abella--goal-overlay-anchor))
                       (lead (unless (save-excursion
                                       (goto-char anchor)
                                       (bolp))
                               "\n"))
                       (body (concat (string-trim-right text) "\n"))
                       (svg (abella--goal-svg-image body)))
                  (move-overlay abella--goal-overlay anchor anchor)
                  (overlay-put abella--goal-overlay 'after-string nil)
                  (overlay-put abella--goal-overlay 'before-string
                               (if svg
                                   (concat lead
                                           (propertize " " 'display svg)
                                           "\n")
                                 (propertize (concat lead body)
                                             'face
                                             'abella-goal-overlay-face))))))))))))

(defun abella--goal-entry-buffer ()
  "Return the entry buffer for goal show/hide commands."
  (cond ((derived-mode-p 'abella-mode) (current-buffer))
        ((buffer-live-p abella--active-buffer) abella--active-buffer)
        (t nil)))

(defun abella--on-window-size-change (_frame)
  "Re-format `*abella-goal*' if its window width changed.
Refits folds locally when only the height changed."
  (when (and (not noninteractive)
             (not (eq (abella--goal-display-mode) 'overlay)))
    (let ((win (get-buffer-window "*abella-goal*" t)))
      (when (window-live-p win)
        (let ((w (max 20 (- (window-body-width win) 1))))
          (if (not (eql w abella--last-goal-width))
              (when (and (abella--process-alive-p)
                         (null abella--in-flight)
                         (null abella--pending-queue)
                         (buffer-live-p abella--active-buffer))
                (setq abella--last-goal-width w)
                (abella--enqueue abella--active-buffer
                                 `((op . "format_goal")
                                   (width . ,w))))
            (abella--goal-refit-for-window win)))))))

(defun abella--goal-refit-for-window (win)
  "Refold `*abella-goal*' for WIN unless the user revealed it."
  (when abella-goal-auto-fit
    (let ((buf (get-buffer "*abella-goal*")))
      (when (buffer-live-p buf)
        (with-current-buffer buf
          (unless abella--goal-manual-show-all
            (abella--goal-fold-to-height
             (window-body-height win))))))))

(define-derived-mode abella-goal-mode special-mode "Abella-Goal"
  "Major mode for the `*abella-goal*' buffer."
  (setq-local font-lock-defaults
              (list (append abella-goals-font-lock-keywords
                            abella-response-font-lock-keywords)))
  (add-to-invisibility-spec 'abella-goal-fold)
  (add-hook 'window-size-change-functions #'abella--on-window-size-change nil t))

(defun abella--collect-display-messages (messages err)
  "Collect (SEVERITY . TEXT) pairs from MESSAGES and optional ERR."
  (let ((entries nil)
        (seen-texts nil))
    (seq-doseq (m messages)
      (let ((sev (or (alist-get 'severity m) "info"))
            (txt (string-trim-right (or (alist-get 'message m) ""))))
        (unless (string-empty-p txt)
          (push (cons sev txt) entries)
          (push txt seen-texts))))
    (when err
      (let ((emsg (string-trim-right (or (alist-get 'message err) ""))))
        (when (and (not (string-empty-p emsg))
                   (not (member emsg seen-texts)))
          (push (cons "error" emsg) entries))))
    (nreverse entries)))

(defun abella--render-goal (goal outcome &optional messages err display)
  "Render GOAL, OUTCOME, MESSAGES, ERR, and DISPLAY.
Always updates `*abella-goal*'; displays it in a window when
the entry buffer's `abella-goal-display' is `window', or as
virtual text below the tip when it is `overlay'."
  (let ((buf (get-buffer-create "*abella-goal*"))
        (entries (abella--collect-display-messages messages err))
        (has-display (and (stringp display) (not (string-empty-p display))))
        (has-body (or goal outcome (and (stringp display)
                                        (not (string-empty-p display))))))
    (with-current-buffer buf
      (unless (derived-mode-p 'abella-goal-mode)
        (abella-goal-mode))
      (abella--goal-clear-folds)
      (let ((inhibit-read-only t))
        (erase-buffer)
        (cond
         (has-display
          (insert display "\n")
          (abella--goal-mark-display-hyps))
         (goal
          (let ((vars (alist-get 'vars goal))
                (hyps (alist-get 'hyps goal))
                (gstr (or (alist-get 'goal goal) ""))
                (more (or (alist-get 'more goal) 0))
                (unfocused (alist-get 'unfocused goal))
                (name (alist-get 'name goal)))
            (when (and name (not (string-empty-p name)))
              (insert (format "Subgoal %s:\n\n" name)))
            (when (> (length vars) 0)
              (insert "Variables:")
              (seq-doseq (v vars)
                (let ((vname (elt v 0))
                      (vval (elt v 1)))
                  (if vval
                      (insert (format " %s = %s" vname vval))
                    (insert (format " %s" vname)))))
              (insert "\n"))
            (seq-doseq (h hyps)
              (let ((beg (point)))
                (insert (format "%s : %s\n" (elt h 0) (elt h 1)))
                (put-text-property beg (point) 'abella-goal-hyp t)))
            (insert "============================\n ")
            (insert gstr "\n")
            (when (> more 0)
              (insert (format "\n(%d more subgoal%s)\n"
                              more (if (= more 1) "" "s"))))
            (when (and unfocused (not (string-empty-p unfocused)))
              (insert "\n" unfocused "\n"))))
         (outcome
          (let ((msg (or (alist-get 'message outcome) "")))
            (insert msg "\n"))))
        (when entries
          (when has-body
            (insert "\n----------------------------\n"))
          (dolist (entry entries)
            (let ((sev (car entry))
                  (txt (cdr entry))
                  (start (point)))
              (insert txt "\n")
              (when (string= sev "error")
                (put-text-property start (point) 'face 'error)))))
        (when (and (not has-body) (null entries))
          (insert "No proof in progress.\n"))
        (let ((new-text (buffer-string)))
          (unless (and abella--goal-manual-show-all
                       abella--goal-last-text
                       (equal new-text abella--goal-last-text))
            (setq abella--goal-manual-show-all nil))
          (setq abella--goal-last-text new-text))
        (goto-char (point-min))))
    (let ((entry (current-buffer)))
      (if (eq (abella--goal-display-mode entry) 'overlay)
          (progn
            (dolist (win (get-buffer-window-list buf nil t))
              (when (window-live-p win)
                (quit-window nil win)))
            (unless noninteractive
              (abella--goal-refresh-overlay entry)
              (when (and has-display
                         (abella--process-alive-p)
                         (buffer-live-p abella--active-buffer)
                         (not (with-current-buffer entry
                                abella--goal-hidden)))
                (let ((w (abella--goal-width entry)))
                  (unless (eql w abella--last-goal-width)
                    (setq abella--last-goal-width w)
                    (abella--enqueue abella--active-buffer
                                     `((op . "format_goal")
                                       (width . ,w))))))))
        (with-current-buffer entry
          (abella--goal-clear-overlay-text))
        (unless (or noninteractive
                    (with-current-buffer entry abella--goal-hidden))
          (when (or has-body entries)
            (unless (get-buffer-window buf t)
              (display-buffer buf '(nil (inhibit-same-window . t)))))
          (let ((win (get-buffer-window buf t)))
            (when (and (window-live-p win)
                       has-display
                       (abella--process-alive-p)
                       (buffer-live-p abella--active-buffer))
              (let ((w (max 20 (- (window-body-width win) 1))))
                (unless (eql w abella--last-goal-width)
                  (setq abella--last-goal-width w)
                  (abella--enqueue abella--active-buffer
                                   `((op . "format_goal")
                                     (width . ,w))))))
            (when (window-live-p win)
              (abella--goal-maybe-auto-fit buf win))))))))

;;;; Goal buffer folding commands

(defun abella-goal-fit ()
  "Fold hypotheses from the top so the main conclusion fits in the viewport.
Other subgoals and messages may still extend past the bottom edge."
  (interactive)
  (let ((buf (get-buffer "*abella-goal*")))
    (unless (buffer-live-p buf)
      (user-error "No Abella goal buffer"))
    (with-current-buffer buf
      (let ((win (get-buffer-window buf t)))
        (unless (window-live-p win)
          (user-error "Abella goal buffer is not displayed"))
        (setq abella--goal-manual-show-all nil)
        (let ((n (abella--goal-fold-to-height
                  (window-body-height win))))
          (when (called-interactively-p 'any)
            (if (> n 0)
                (message "Abella: folded %d %s" n
                         (if (= n 1)
                             "hypothesis" "hypotheses"))
              (message "Abella: goal fits, nothing folded")))
          n)))))

(defun abella-goal-show-all ()
  "Reveal hypotheses folded by `abella-goal-fit'.
Stays revealed until the goal text changes."
  (interactive)
  (let ((buf (get-buffer "*abella-goal*")))
    (unless (buffer-live-p buf)
      (user-error "No Abella goal buffer"))
    (with-current-buffer buf
      (abella--goal-clear-folds)
      (setq abella--goal-manual-show-all t))
    (when (called-interactively-p 'any)
      (message "Abella: all hypotheses revealed"))))

(defun abella-goal-show ()
  "Show the goal display hidden by `abella-goal-hide'.
Works for both `window' and `overlay' in `abella-goal-display'."
  (interactive)
  (let ((buf (abella--goal-entry-buffer)))
    (unless (buffer-live-p buf)
      (user-error "No Abella session buffer"))
    (with-current-buffer buf
      (setq abella--goal-hidden nil))
    (if (eq (abella--goal-display-mode buf) 'overlay)
        (abella--goal-refresh-overlay buf)
      (let ((gbuf (get-buffer "*abella-goal*")))
        (unless (buffer-live-p gbuf)
          (user-error "No Abella goal buffer"))
        (unless noninteractive
          (display-buffer gbuf '(nil (inhibit-same-window . t))))))))

(defun abella-goal-hide ()
  "Hide the goal display until `abella-goal-show'.
Buries the goal window or clears the overlay."
  (interactive)
  (let ((buf (abella--goal-entry-buffer)))
    (unless (buffer-live-p buf)
      (user-error "No Abella session buffer"))
    (with-current-buffer buf
      (setq abella--goal-hidden t))
    (if (eq (abella--goal-display-mode buf) 'overlay)
        (with-current-buffer buf
          (abella--goal-clear-overlay-text))
      (abella--bury-goal-buffer))))

(defun abella-goal-toggle ()
  "Toggle the goal display.
Shows the display if hidden by `abella-goal-hide', hides it
otherwise.  Works for both `window' and `overlay' displays."
  (interactive)
  (let ((buf (abella--goal-entry-buffer)))
    (unless (buffer-live-p buf)
      (user-error "No Abella session buffer"))
    (if (with-current-buffer buf abella--goal-hidden)
        (abella-goal-show)
      (abella-goal-hide))))

(defun abella-goal-swap-display ()
  "Swap the goal display between `window' and `overlay'.
Sets the buffer-local `abella-goal-display' and re-displays the
cached goal immediately, so it works mid-proof without moving the
tip.  When the prover is idle, re-requests goal formatting at the
new width; any in-flight check renders in the new mode on arrival."
  (interactive)
  (let ((buf (abella--goal-entry-buffer)))
    (unless (buffer-live-p buf)
      (user-error "No Abella session buffer"))
    (let ((mode (with-current-buffer buf
                  (setq abella-goal-display
                        (if (eq abella-goal-display 'overlay)
                            'window
                          'overlay))
                  abella-goal-display)))
      (if (with-current-buffer buf abella--goal-hidden)
          (message "Abella goal display: %s (hidden)" mode)
        (if (eq mode 'overlay)
            (progn
              (let ((gbuf (get-buffer "*abella-goal*")))
                (when (buffer-live-p gbuf)
                  (dolist (win (get-buffer-window-list gbuf nil t))
                    (when (window-live-p win)
                      (quit-window nil win)))))
              (unless noninteractive
                (abella--goal-refresh-overlay buf))
              (when (and (abella--process-alive-p)
                         (null abella--in-flight)
                         (null abella--pending-queue)
                         (eq abella--active-buffer buf))
                (let ((w (abella--goal-width buf)))
                  (unless (eql w abella--last-goal-width)
                    (setq abella--last-goal-width w)
                    (abella--enqueue buf `((op . "format_goal")
                                           (width . ,w)))))))
          (with-current-buffer buf
            (abella--goal-clear-overlay-text))
          (let ((gbuf (get-buffer "*abella-goal*")))
            (when (buffer-live-p gbuf)
              (unless noninteractive
                (unless (get-buffer-window gbuf t)
                  (display-buffer gbuf '(nil (inhibit-same-window . t)))))
              (let ((win (get-buffer-window gbuf t)))
                (when (window-live-p win)
                  (abella--goal-maybe-auto-fit gbuf win)
                  (when (and (abella--process-alive-p)
                             (null abella--in-flight)
                             (null abella--pending-queue)
                             (eq abella--active-buffer buf))
                    (let ((w (max 20 (- (window-body-width win) 1))))
                      (unless (eql w abella--last-goal-width)
                        (setq abella--last-goal-width w)
                        (abella--enqueue buf `((op . "format_goal")
                                               (width . ,w)))))))))))
        (message "Abella goal display: %s" mode))
      mode)))

(defun abella--goal-maybe-auto-fit (buf win)
  "Fold BUF to fit WIN when `abella-goal-auto-fit' is non-nil.
Skips folding if the user revealed the current goal text."
  (when (and abella-goal-auto-fit
             (not (eq (abella--goal-display-mode) 'overlay))
             (buffer-live-p buf)
             (window-live-p win))
    (with-current-buffer buf
      (unless abella--goal-manual-show-all
        (abella--goal-fold-to-height (window-body-height win))))))

(defun abella--bury-goal-buffer (&optional _resp)
  "Bury `*abella-goal*' and quit the windows showing it.
Clears the inline overlay as well.  Hides the stale goal after
`abella-reset'; also runs as the `init' callback so the async
re-render does not pop it back up."
  (abella--goal-clear-overlay-text)
  (when (buffer-live-p abella--active-buffer)
    (with-current-buffer abella--active-buffer
      (abella--goal-clear-overlay-text)))
  (let ((gbuf (get-buffer "*abella-goal*")))
    (when (buffer-live-p gbuf)
      (dolist (win (get-buffer-window-list gbuf nil t))
        (when (window-live-p win)
          (quit-window nil win)))
      (with-current-buffer gbuf
        (bury-buffer)))))

;;;; Process management and JSON-line protocol

(defun abella--buffer-root (buf)
  "Return the file path to report as root for BUF."
  (with-current-buffer buf
    (or (buffer-file-name buf)
        (expand-file-name (buffer-name buf) default-directory))))

(defun abella--process-alive-p ()
  "Return non-nil if the helper process is running."
  (and (processp abella--process)
       (process-live-p abella--process)))

(defun abella--unlock-active ()
  "Unlock `abella--active-buffer' if it is live."
  (when (buffer-live-p abella--active-buffer)
    (with-current-buffer abella--active-buffer
      (setq abella--busy nil))))

(defun abella--sentinel (proc event)
  "Handle helper PROC termination EVENT."
  (when (eq proc abella--process)
    (abella--unlock-active)
    (when (processp abella--stderr-process)
      (ignore-errors (delete-process abella--stderr-process)))
    (let ((rest (string-trim abella--stderr-line-buffer)))
      (unless (string-empty-p rest)
        (message "Abella stderr: %s" rest)))
    (setq abella--in-flight nil
          abella--pending-queue nil
          abella--process nil
          abella--stderr-process nil
          abella--line-buffer ""
          abella--stderr-line-buffer "")
    (unless (memq (process-status proc) '(run open))
      (let ((trimmed (string-trim event)))
        (unless (string= trimmed "finished")
          (message "Abella helper exited: %s" trimmed))))))

(defun abella--handle-response (resp)
  "Apply parsed JSON response RESP to the in-flight request."
  (let* ((req abella--in-flight)
         (buf (plist-get req :buffer))
         (cb (plist-get req :callback)))
    (setq abella--in-flight nil)
    (when (buffer-live-p buf)
      (with-current-buffer buf
        (setq abella--busy nil)
        (let* ((status (alist-get 'status resp))
               (interrupted (alist-get 'interrupted resp))
               (tip (or (alist-get 'tip resp) 0))
               (skip-b (or (alist-get 'skip_boundary resp) 0))
               (steps (alist-get 'steps resp))
               (goal (alist-get 'goal resp))
               (display (alist-get 'display resp))
               (outcome (alist-get 'outcome resp))
               (messages (alist-get 'messages resp))
               (err (alist-get 'error resp)))
          (setq abella--tip tip
                abella--skip-boundary skip-b
                abella--steps (append steps nil))
          (abella--update-overlays)
          (if (and (string= status "error") err)
              (let ((efrom (or (alist-get 'from err) tip))
                    (eto (or (alist-get 'to err) tip))
                    (emsg (or (alist-get 'message err) "Abella error")))
                (abella--set-error-overlay efrom eto)
                (message "Abella error: %s" emsg))
            (abella--clear-error-overlay))
          (when interrupted
            (message "Abella interrupted."))
          (abella--render-goal goal outcome messages
                               (and (string= status "error") err)
                               display)
          (when cb
            (funcall cb resp)))))
    (abella--dispatch-next)))

(defun abella--stderr-filter (proc chunk)
  "Process filter for helper stderr PROC receiving CHUNK."
  (when (eq proc abella--stderr-process)
    (setq abella--stderr-line-buffer
          (concat abella--stderr-line-buffer chunk))
    (while (string-match "\n" abella--stderr-line-buffer)
      (let ((line (string-trim-right
                   (substring abella--stderr-line-buffer
                              0 (match-beginning 0)))))
        (setq abella--stderr-line-buffer
              (substring abella--stderr-line-buffer (match-end 0)))
        (unless (string-empty-p line)
          (message "Abella stderr: %s" line))))))

(defun abella--filter (proc chunk)
  "Process filter for helper PROC receiving CHUNK."
  (when (eq proc abella--process)
    (setq abella--line-buffer (concat abella--line-buffer chunk))
    (while (string-match "\n" abella--line-buffer)
      (let ((line (substring abella--line-buffer 0 (match-beginning 0))))
        (setq abella--line-buffer (substring abella--line-buffer (match-end 0)))
        (when (not (string-empty-p (string-trim line)))
          (let ((resp
                 (condition-case err
                     (json-parse-string line
                                        :object-type 'alist
                                        :null-object nil
                                        :false-object nil)
                   (json-error
                    (message "Abella protocol parse error: %s"
                             (error-message-string err))
                    nil))))
            (when resp
              (condition-case err
                  (abella--handle-response resp)
                (error
                 (abella--unlock-active)
                 (setq abella--in-flight nil)
                 (message "Abella response error: %s"
                          (error-message-string err))
                 (abella--dispatch-next))))))))))

(defun abella--ensure-process ()
  "Start the `abella_emacs' helper process if not running."
  (unless (abella--process-alive-p)
    (when (processp abella--stderr-process)
      (ignore-errors (delete-process abella--stderr-process)))
    (setq abella--line-buffer ""
          abella--stderr-line-buffer ""
          abella--stderr-process nil
          abella--in-flight nil
          abella--pending-queue nil)
    (let* ((process-connection-type nil)
           (stderr-proc (make-pipe-process
                         :name "abella-emacs-stderr"
                         :buffer nil
                         :coding 'utf-8-unix
                         :noquery t
                         :filter #'abella--stderr-filter
                         :sentinel #'ignore)))
      (setq abella--stderr-process stderr-proc)
      (condition-case err
          (setq abella--process
                (make-process
                 :name "abella-emacs"
                 :buffer nil
                 :command (list abella-emacs-program)
                 :coding 'utf-8-unix
                 :noquery t
                 :stderr stderr-proc
                 :filter #'abella--filter
                 :sentinel #'abella--sentinel))
        (error
         (ignore-errors (delete-process stderr-proc))
         (setq abella--stderr-process nil)
         (signal (car err) (cdr err)))))))

(defun abella--dispatch-next ()
  "Send the next queued request if none is currently in flight."
  (when (and (null abella--in-flight)
             abella--pending-queue
             (abella--process-alive-p))
    (let* ((req (pop abella--pending-queue))
           (buf (plist-get req :buffer))
           (payload (plist-get req :payload)))
      (if (not (buffer-live-p buf))
          (abella--dispatch-next)
        (setq abella--in-flight req)
        (with-current-buffer buf
          (setq abella--busy t))
        (process-send-string abella--process
                             (concat (json-encode payload) "\n"))))))

(defun abella--enqueue (buf payload &optional callback)
  "Enqueue JSON PAYLOAD for BUF with optional CALLBACK."
  (abella--ensure-process)
  (let* ((w (or (alist-get 'width payload) (abella--goal-width buf)))
         (full-payload (if (assq 'width payload)
                           payload
                         (cons (cons 'width w) payload))))
    (setq abella--last-goal-width w)
    (setq abella--pending-queue
          (append abella--pending-queue
                  (list (list :buffer buf :payload full-payload :callback callback)))))
  (abella--dispatch-next))

(defun abella--ensure-session (buf)
  "Ensure helper session is initialized for BUF."
  (abella--ensure-process)
  (unless (eq abella--active-buffer buf)
    (when (buffer-live-p abella--active-buffer)
      (with-current-buffer abella--active-buffer
        (abella--reset-buffer-state)))
    (setq abella--active-buffer buf)
    (with-current-buffer buf
      (abella--reset-buffer-state))
    (abella--enqueue
     buf
     `((op . "init")
       (root . ,(abella--buffer-root buf))
       (strict . ,(if abella-strict t :json-false))
       (nameMode . ,(symbol-name abella-name-mode))))))

(defun abella--send-request (buf payload &optional callback)
  "Ensure session for BUF and send PAYLOAD with CALLBACK."
  (abella--ensure-session buf)
  (abella--enqueue buf payload callback))

;;;; Edit locking and auto-rewind

(defun abella--before-change (_beg _end)
  "Reject user edits while a check request is in flight."
  (when (and abella--busy (not abella--internal-edit))
    (user-error "Abella is busy checking; use C-c C-c to interrupt")))

(defun abella--after-change (beg _end _len)
  "Auto-rewind if an edit touches the checked prefix before `abella--tip'."
  (when (and (not abella--internal-edit)
             (> abella--tip 0))
    (let ((beg-byte (abella--pos-to-byte beg)))
      (when (< beg-byte abella--tip)
        (if (and (> abella--skip-boundary 0)
                 (< beg-byte abella--skip-boundary))
            (setq abella--tip 0
                  abella--skip-boundary 0
                  abella--steps nil)
          (let ((kept nil))
            (dolist (s abella--steps)
              (when (<= (alist-get 'to s) beg-byte)
                (push s kept)))
            (setq abella--steps (nreverse kept))
            (setq abella--tip
                  (if abella--steps
                      (alist-get 'tip (car (last abella--steps)))
                    0))))
        (abella--clear-error-overlay)
        (abella--update-overlays)
        (when (and (eq abella--active-buffer (current-buffer))
                   (abella--process-alive-p))
          (abella--enqueue (current-buffer)
                           `((op . "rewind")
                             (offset . ,beg-byte))))))))

;;;; Interactive commands

(defun abella--ensure-supported-file ()
  "Signal an error if the current buffer is busy."
  (when abella--busy
    (user-error "Abella is busy checking; use C-c C-c to interrupt")))

(defun abella-check-to-cursor (&optional no-skip)
  "Check or rewind to point.
With prefix argument NO-SKIP, disable skip-to-target optimization."
  (interactive "P")
  (abella--ensure-supported-file)
  (let* ((buf (current-buffer))
         (cursor (abella--pos-to-byte (point)))
         (text (buffer-substring-no-properties (point-min) (point-max))))
    (abella--send-request
     buf
     `((op . "check_to")
       (cursor . ,cursor)
       (text . ,text)
       (noSkip . ,(if no-skip t :json-false))))))

(defun abella-check-next ()
  "Check the single command starting at the current tip."
  (interactive)
  (abella--ensure-supported-file)
  (let* ((buf (current-buffer))
         (orig-pos (point))
         (old-tip-pos (abella--byte-to-pos abella--tip))
         (at-tip (= orig-pos old-tip-pos))
         (text (buffer-substring-no-properties (point-min) (point-max))))
    (abella--send-request
     buf
     `((op . "check_next")
       (text . ,text))
     (lambda (resp)
       (when (and at-tip
                  (string= (alist-get 'status resp) "ok")
                  (not (alist-get 'interrupted resp)))
         (goto-char (abella--byte-to-pos (or (alist-get 'tip resp) 0))))))))

(defun abella-undo-prev ()
  "Undo the last checked command."
  (interactive)
  (abella--ensure-supported-file)
  (let* ((buf (current-buffer))
         (orig-pos (point))
         (old-tip-pos (abella--byte-to-pos abella--tip))
         (at-or-after (>= orig-pos old-tip-pos)))
    (abella--send-request
     buf
     '((op . "undo_prev"))
     (lambda (resp)
       (when at-or-after
         (goto-char (abella--byte-to-pos (or (alist-get 'tip resp) 0))))))))

(defun abella-check-buffer ()
  "Check the entire buffer."
  (interactive)
  (abella--ensure-supported-file)
  (let ((buf (current-buffer))
        (text (buffer-substring-no-properties (point-min) (point-max))))
    (abella--send-request
     buf
     `((op . "check_all")
       (text . ,text)))))

(defun abella-interrupt ()
  "Interrupt a running Abella check."
  (interactive)
  (if (abella--process-alive-p)
      (interrupt-process abella--process)
    (message "No Abella helper process is running.")))

(defun abella-goto-tip ()
  "Move point to the end of the checked prefix and scroll into view."
  (interactive)
  (let ((pos (abella--byte-to-pos abella--tip)))
    (goto-char pos)
    (when (get-buffer-window (current-buffer))
      (recenter))))

(defun abella-reset ()
  "Reset the Abella session for the current buffer.
Buries the `*abella-goal*' buffer."
  (interactive)
  (let ((buf (if (derived-mode-p 'abella-mode)
                 (current-buffer)
               abella--active-buffer)))
    (when (buffer-live-p buf)
      (with-current-buffer buf
        (abella--reset-buffer-state))
      (abella--bury-goal-buffer)
      (when (abella--process-alive-p)
        (setq abella--active-buffer buf)
        (abella--enqueue
         buf
         `((op . "init")
           (root . ,(abella--buffer-root buf))
           (strict . ,(if abella-strict t :json-false))
           (nameMode . ,(symbol-name abella-name-mode)))
         #'abella--bury-goal-buffer)))))

(defun abella-restart ()
  "Kill and restart the `abella_emacs' helper process.
Buries the `*abella-goal*' buffer."
  (interactive)
  (when (processp abella--process)
    (ignore-errors (delete-process abella--process)))
  (when (processp abella--stderr-process)
    (ignore-errors (delete-process abella--stderr-process)))
  (setq abella--process nil
        abella--stderr-process nil
        abella--in-flight nil
        abella--pending-queue nil
        abella--line-buffer ""
        abella--stderr-line-buffer "")
  (when (buffer-live-p abella--active-buffer)
    (with-current-buffer abella--active-buffer
      (abella--reset-buffer-state)))
  (setq abella--active-buffer nil)
  (abella--bury-goal-buffer)
  (when (derived-mode-p 'abella-mode)
    (abella--ensure-session (current-buffer))))

(defun abella-set-name-mode (mode)
  "Set hypothesis naming discipline to MODE.
MODE is `relaxed', `warn', or `strict'.  Changing it resets
the prover session."
  (interactive
   (list (intern (completing-read "Name mode: "
                                  '("relaxed" "warn" "strict")
                                  nil t))))
  (unless (memq mode '(relaxed warn strict))
    (user-error "Invalid name mode: %s" mode))
  (customize-set-variable 'abella-name-mode mode)
  (message "Abella name mode: %s" mode))

;;;; Phase 3: Bullet-driven indentation

(defconst abella--top-command-regexp
  (concat "^\\s-*\\("
          (regexp-opt '("Theorem" "Axiom" "Define" "CoDefine"
                        "Kind" "Type" "Import" "Specification"
                        "Split" "Close" "Query" "Set" "Show"
                        "Suspend" "Module" "End"))
          "\\)\\_>")
  "Regexp matching an Abella top-level command at line start.")

(defun abella--in-comment-or-string-p (&optional pos)
  "Return non-nil if POS (default point) is inside a comment or string."
  (save-excursion
    (save-match-data
      (let ((ppss (syntax-ppss pos)))
        (or (nth 3 ppss) (nth 4 ppss))))))

(defun abella--find-enclosing-context ()
  "Scan backward from current line to find enclosing top-level command.
Returns a plist (:kind KIND :col COL :header-end POS :module-depth N)."
  (save-excursion
    (beginning-of-line)
    (let ((case-fold-search nil)
          (limit (point))
          (top-pos nil)
          (top-kw nil)
          (top-col 0)
          (mod-depth 0))
      ;; Compute module nesting depth from point-min up to limit.
      (goto-char (point-min))
      (while (re-search-forward "^\\s-*\\(Module\\|End\\)\\_>" limit t)
        (unless (abella--in-comment-or-string-p (match-beginning 1))
          (if (string= (match-string 1) "Module")
              (setq mod-depth (1+ mod-depth))
            (setq mod-depth (max 0 (1- mod-depth))))))
      ;; Find last top-level command before limit.
      (goto-char limit)
      (while (and (not top-pos)
                  (re-search-backward abella--top-command-regexp (point-min) t))
        (unless (abella--in-comment-or-string-p (match-beginning 1))
          (setq top-pos (match-beginning 1)
                top-kw (match-string-no-properties 1)
                top-col (save-excursion
                          (goto-char top-pos)
                          (current-indentation)))))
      ;; Find the terminating '.' of that top-level command (if any).
      (let ((header-end nil))
        (when top-pos
          (goto-char top-pos)
          (while (and (not header-end)
                      (re-search-forward "\\." limit t))
            (unless (abella--in-comment-or-string-p (match-beginning 0))
              ;; Ensure '.' is not part of a qualified identifier (Foo.x).
              (when (or (eobp)
                        (looking-at-p "[ \t\n\r%]\\|/\\*"))
                (setq header-end (point))))))
        (list :kind top-kw
              :pos top-pos
              :col top-col
              :header-end header-end
              :module-depth mod-depth)))))

(defun abella--build-bullet-stack (start-pos limit)
  "Scan from START-POS to LIMIT building active bullet stack.
Each entry is (TOKEN BULLET-COL CONTENT-COL), newest first."
  (let ((stack nil))
    (save-excursion
      (goto-char start-pos)
      (while (< (point) limit)
        (beginning-of-line)
        (when (and (< (point) limit)
                   (not (abella--in-comment-or-string-p (point)))
                   (looking-at abella-bullet-regexp))
          (let* ((tok (match-string-no-properties 1))
                 (bcol (save-excursion
                         (goto-char (match-beginning 1))
                         (current-column)))
                 (ccol (+ bcol (length tok) 1))
                 (existing (assoc tok stack)))
            (if existing
                (while (and stack (not (equal (caar stack) tok)))
                  (pop stack))
              (push (list tok bcol ccol) stack))))
        (forward-line 1)))
    stack))

(defun abella--prev-code-line ()
  "Return (INDENT . TEXT) for the previous code line, or nil.
Skips blank lines, full-line `%` comments, and lines inside
`/* ... */` comments.  TEXT is the raw line contents."
  (save-excursion
    (beginning-of-line)
    (let ((result nil))
      (while (and (not result)
                  (> (point) (point-min)))
        (forward-line -1)
        (beginning-of-line)
        (cond
         ((looking-at-p "^[ \t]*$") nil)
         ((looking-at-p "^[ \t]*%") nil)
         ((nth 4 (syntax-ppss (point))) nil)
         (t
          (setq result
                (cons (current-indentation)
                      (buffer-substring-no-properties
                       (line-beginning-position)
                       (line-end-position)))))))
      result)))

(defun abella--prev-code-pos ()
  "Return beginning position of the previous code line, or nil.
Skips blank lines, full-line `%` comments, and lines inside
`/* ... */` comments."
  (save-excursion
    (beginning-of-line)
    (let ((result nil))
      (while (and (not result)
                  (> (point) (point-min)))
        (forward-line -1)
        (beginning-of-line)
        (cond
         ((looking-at-p "^[ \t]*$") nil)
         ((looking-at-p "^[ \t]*%") nil)
         ((nth 4 (syntax-ppss (point))) nil)
         (t (setq result (point)))))
      result)))

(defun abella--define-by-seen-p (start limit)
  "Return non-nil if a `by' keyword occurs in [START, LIMIT).
Matches outside comments and strings only."
  (when (and start limit (< start limit))
    (save-excursion
      (goto-char start)
      (let ((case-fold-search nil)
            (found nil))
        (while (and (not found)
                    (re-search-forward "\\_<by\\_>" limit t))
          (unless (abella--in-comment-or-string-p (match-beginning 0))
            (setq found t)))
        found))))

(defun abella--prev-nonblank-indent ()
  "Return indentation of the previous non-blank line, or 0."
  (save-excursion
    (beginning-of-line)
    (if (re-search-backward "^[ \t]*[^ \t\n]" (point-min) t)
        (current-indentation)
      0)))

(defun abella--compute-indent ()
  "Compute target indentation column for the current line."
  (save-excursion
    (beginning-of-line)
    (let* ((case-fold-search nil)
           (cur-indent (current-indentation))
           (is-blank (looking-at-p "^[ \t]*$"))
           (is-comment (looking-at-p "^[ \t]*%"))
           (ctx (abella--find-enclosing-context))
           (kind (plist-get ctx :kind))
           (top-col (plist-get ctx :col))
           (header-end (plist-get ctx :header-end))
           (mod-depth (plist-get ctx :module-depth))
           (base (* 2 mod-depth)))
      (cond
       ;; Inside a multi-line /* ... */ comment: keep existing indent.
       ((nth 4 (syntax-ppss (point)))
        cur-indent)
       ;; Top-level command line.
       ((looking-at abella--top-command-regexp)
        (let ((kw (match-string-no-properties 1)))
          (if (string= kw "End")
              (* 2 (max 0 (1- mod-depth)))
            base)))
       ;; No enclosing top-level command.
       ((null kind) base)
       ;; Inside a Theorem/Axiom proof (after terminating '.').
       ((and (member kind '("Theorem" "Axiom")) header-end)
        (let ((stack (abella--build-bullet-stack header-end (point))))
          (cond
           (is-comment
            (if (not is-blank)
                cur-indent
              (if stack (nth 2 (car stack)) base)))
           ((looking-at abella-bullet-regexp)
            (let* ((tok (match-string-no-properties 1))
                   (existing (assoc tok stack)))
              (cond
               (existing (nth 1 existing))
               (stack (nth 2 (car stack)))
               (t base))))
           (stack
            (nth 2 (car stack)))
           (is-blank
            (let ((prev (abella--prev-code-pos)))
              (if (or (null prev) (< prev header-end))
                  top-col
                (max (abella--prev-nonblank-indent) top-col))))
           (t
            (max cur-indent top-col)))))
       ;; Inside a Theorem/Axiom statement header (before terminating '.').
       ((member kind '("Theorem" "Axiom"))
        (cond
         (is-comment (if (not is-blank) cur-indent (+ top-col 2)))
         ((looking-at-p "^[ \t]*\\(/\\\\\\|\\\\/\\)") top-col)
         ((and (not is-blank) (> cur-indent top-col)) cur-indent)
         (t (+ top-col 2))))
       ;; Inside Define / CoDefine declaration (before terminating '.').
       ((and (member kind '("Define" "CoDefine")) (null header-end))
        (cond
         (is-comment (if (not is-blank) cur-indent (+ top-col 2)))
         ((looking-at-p "^[ \t]*\\(;\\|by\\_>\\)") top-col)
         ((looking-at-p "^[ \t]*\\(/\\\\\\|\\\\/\\)") (+ top-col 2))
         (t
          (let* ((top-pos (plist-get ctx :pos))
                 (limit (point))
                 (after-by (abella--define-by-seen-p top-pos limit)))
            (if (not after-by)
                ;; Signature before `by': keep deeper indent, else +2.
                (if (and (not is-blank) (> cur-indent top-col))
                    cur-indent
                  (+ top-col 2))
              ;; Clause bodies after `by': base is one level out
              ;; from the clause head content (past any `; ').
              (let ((prev (abella--prev-code-line)))
                (cond
                 ((null prev)
                  (if (and (not is-blank) (> cur-indent top-col))
                      cur-indent
                    (+ top-col 2)))
                 ((string-match-p ":=\\s-*\\(%.*\\)?$"
                                  (cdr prev))
                  (+ top-col 4))
                 ((string-match-p ",\\s-*\\(%.*\\)?$"
                                  (cdr prev))
                  (+ (car prev) 2))
                 ((string-match-p "\\(/\\\\\\|\\\\/\\|->\\)\\s-*\\(%.*\\)?$"
                                  (cdr prev))
                  (car prev))
                 ((and (not is-blank) (> cur-indent top-col))
                  cur-indent)
                 (t (+ top-col 2)))))))))
       ;; After any other completed top-level command.
       (header-end base)
       ;; Continuation of other top-level command.
       (t (+ top-col 2))))))

(defun abella-indent-line ()
  "Indent the current line according to Abella's bullet-driven rules."
  (interactive)
  (let ((abella--internal-edit t)
        (target (abella--compute-indent))
        (offset (- (point) (save-excursion (back-to-indentation) (point)))))
    (unless (= (current-indentation) target)
      (save-excursion
        (beginning-of-line)
        (delete-horizontal-space)
        (indent-to target)))
    (if (> offset 0)
        (goto-char (+ (save-excursion (back-to-indentation) (point)) offset))
      (back-to-indentation))))

;;;; Keymap and major mode

(defvar abella-mode-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "C-c RET") #'abella-check-to-cursor)
    (define-key map (kbd "C-c <C-return>") #'abella-check-to-cursor)
    (define-key map (kbd "C-c C-n") #'abella-check-next)
    (define-key map (kbd "C-c C-p") #'abella-goal-toggle)
    (define-key map (kbd "C-c C-o") #'abella-goal-swap-display)
    (define-key map (kbd "C-c C-u") #'abella-undo-prev)
    (define-key map (kbd "C-c C-b") #'abella-check-buffer)
    (define-key map (kbd "C-c C-c") #'abella-interrupt)
    (define-key map (kbd "C-c C-x") #'abella-reset)
    (define-key map (kbd "C-c .") #'abella-goto-tip)
    (define-key map (kbd "C-c C-.") #'abella-goto-tip)
    map)
  "Keymap for `abella-mode'.")

;;;###autoload
(define-derived-mode abella-mode prog-mode "Abella"
  "Bespoke major mode for interactive Abella theorem proving.

Replicates the Abella Web checking model on the local file system using
the stateful `abella_emacs' helper process:

- A checked prefix [0, tip) is highlighted (`abella-checked-face', or
  `abella-skipped-face' for [0, skip_boundary) when skip-to-target is
  used).  The checked prefix remains editable; edits before the tip
  automatically rewind the prover state to the preceding command
  boundary.
- Structured goals, proof outcomes, and Abella messages are displayed in
  `*abella-goal*`.
- Bullet-driven indentation is bound to `TAB' (`abella-indent-line').

Keybindings:
\\{abella-mode-map}"
  (let ((entries abella-syntax-table-entries))
    (while entries
      (modify-syntax-entry (car entries) (cadr entries))
      (setq entries (cddr entries))))
  (setq-local font-lock-defaults '(abella-font-lock-keywords))
  (setq-local comment-start "%")
  (setq-local comment-end "")
  (setq-local comment-start-skip "%+\\s-*")
  (setq-local indent-line-function #'abella-indent-line)
  (setq abella-goal-display abella-goal-display-default)
  (add-hook 'before-change-functions #'abella--before-change nil t)
  (add-hook 'after-change-functions #'abella--after-change nil t))

;;;###autoload
(add-to-list 'auto-mode-alist '("\\.thm\\'" . abella-mode))
;;;###autoload
(add-to-list 'auto-mode-alist '("\\.thmod\\'" . abella-mode))

(provide 'abella)

;;; abella.el ends here
