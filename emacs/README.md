# Abella Mode for GNU Emacs

`emacs/abella.el` provides a bespoke `abella-mode` for `.thm` and `.thmod`
files, replicating the Abella Web checking model on the local file system
via the stateful `abella_emacs` helper process.

`emacs/lprolog.el` provides `lprolog-mode` for `.sig` and `.mod` files.

## Setup

1. Build and install Abella (including `abella_emacs`):

   ```sh
   make all
   ```

   If `abella_emacs` is not on your `PATH`, set `abella-emacs-program`:

   ```elisp
   (setq abella-emacs-program "/path/to/abella_emacs")
   ```

2. Add the `emacs/` directory to `load-path` and load `abella` and `lprolog`:

   ```elisp
   (add-to-list 'load-path "/path/to/abella/emacs")
   (require 'abella)
   (require 'lprolog)
   ```

## Keybindings

| Binding | Command | Action |
|---|---|---|
| `C-c RET` / `C-c <C-return>` | `abella-check-to-cursor` | Check or rewind to point (`C-u` disables skip-to-target) |
| `C-c C-n` | `abella-check-next` | Check the single command at the tip |
| `C-c C-p` | `abella-goal-toggle` | Show/hide the goal display |
| `C-c C-o` | `abella-goal-swap-display` | Swap window/overlay goal display |
| `C-c C-u` | `abella-undo-prev` | Undo the last checked command |
| `C-c C-b` | `abella-check-buffer` | Check the entire buffer |
| `C-c C-c` | `abella-interrupt` | Interrupt a running check (`SIGINT`) |
| `C-c C-x` | `abella-reset` | Reset the Abella session and bury `*abella-goal*` |
| `C-c .` / `C-c C-.` | `abella-goto-tip` | Jump to the current tip |

## Buffers and Overlays

- **Checked prefix** `[skip_boundary, tip)`: highlighted with `abella-checked-face`.
  The prefix remains editable; editing before the tip automatically rewinds the
  prover state to the preceding command boundary.
- **Skipped prefix** `[0, skip_boundary)`: when `C-c RET` starts from a fresh
  session inside a theorem, earlier theorems are admitted in-memory and
  highlighted with `abella-skipped-face`.
- **`*abella-goal*`**: displays the current sequent, remaining subgoals,
  proof outcome, and any Abella messages or errors. When the sequent is
  taller than its window, a leading block of hypotheses is folded so the
  conclusion below `============================` fits in the viewport;
  use `M-x abella-goal-fit` to refold and `M-x abella-goal-show-all` to
  reveal everything (a reveal lasts until the goal changes).
- **Overlay display**: when the buffer-local `abella-goal-display` is `overlay`, the same
  goal display is shown as virtual text below the checked tip (never
  popping a window). Use `C-c C-o` (`abella-goal-swap-display`) to swap
  between `window` and `overlay` mid-proof without moving the tip, and
  `C-c C-p` (`abella-goal-toggle`) or `M-x abella-goal-show` / `M-x abella-goal-hide`
  to show or hide the display in either mode.

## Customization

- `abella-strict` (default `nil`): treat stratification warnings as errors.
- `abella-name-mode` (default `relaxed`): hypothesis naming discipline
  (`relaxed`, `warn`, or `strict`). Changing either flag resets the session.
- `abella-goal-auto-fit` (default `t`): automatically fold leading
  hypotheses in `*abella-goal*` so the conclusion fits in the viewport.
- `abella-goal-display-default` (default `window`): default goal display
  for new buffers; `window` shows `*abella-goal*` in a separate window,
  `overlay` shows the same display below the tip.
- `abella-goal-display`: buffer-local display mode, initialized from
  `abella-goal-display-default`. Set per buffer (e.g. `setq-local`) or
  swap mid-proof with `C-c C-o` (`abella-goal-swap-display`); takes
  effect on the next render (swap re-displays immediately).

## Known Limitations

- One checked entry buffer is active at a time; switching entry buffers resets
  the helper session.
- Imported dependencies (`.thm`, `.thmod`, `.sig`, `.mod`) are read from disk.
  If you edit a dependency in another buffer, save it and run `M-x abella-reset`
  in the entry buffer.
