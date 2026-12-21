Changes in 2.1.1-dev from 2.1.0.2
---------------------------------

### Additions

* Added the `rewrite` tactic for using equality hypotheses (including
  non-pattern, flex-flex, polymorphic, and `nabla`-quantified equalities)
  as directional rewrites. The general form is
  `[hint] rewrite [-> | <-] [*]H [@ n1 n2 ...] [(H1 H2 ... | all)]`.
  By default, `rewrite H` replaces all non-overlapping occurrences of the
  left-hand side of `H` with its right-hand side in the goal; `<-`
  reverses the direction, `*H` clears `H` after rewriting, `@ n1 ...`
  selects 1-indexed occurrences in left-to-right order, `(H1 ...)`
  targets specific hypotheses (or adds a new hypothesis when a naming
  hint is supplied for a single target), and `(all)` rewrites across all
  other hypotheses and the goal. Matching is syntactic up to
  alpha-beta-eta conversion (including curried prefixes), avoids variable
  capture, and preserves inductive/coinductive restrictions. See
  `examples/rewrite/` for examples.
* Added mutually recursive theorem blocks
  (`Theorem first : ..., second : ... .`) that prove the conjunction of
  their declarations and install each statement as a separate theorem
  without a joined name or `Split` command.

### Changes

* ***BREAKING CHANGE*** The depth argument to `fchain` now counts only
  releases of the rightmost lemma in the lemma list, and defaults to 1
  when omitted (previously it counted every release and defaulted to
  the number of lemmas).

### Bugfixes

* `accum_sig` and `accumulate` now resolve the named specification
  relative to the directory of the `.sig`/`.mod` file that names it,
  like `Specification` and `Import`, instead of relative to the
  current working directory. Previously, a specification in a
  subdirectory that accumulated a sibling specification could only
  be read when Abella was run from that directory; `abella_dep`
  likewise failed to find the accumulated files.
* Fixed the Emacs goal overlay to use the default foreground color instead
  of inheriting it from the buffer.
* A repeated theorem name in a module is now rejected at its statement
  rather than after its proof.
* Fixed `--strict-names` wrongly rejecting explicitly named variables
  when a naming hint collides with a sibling variable's system-generated
  name. All hint-named variables are now retained as user-named.
* Dotless subgoal naming hints (`hspec =>`) now name variables and
  hypotheses produced by earlier steps of a `;` tactical, not just the
  final tactic.


Changes in 2.1.0.2 from 2.1.0
-----------------------------

This is a tiny bugfix release for Windows and FreeBSD.

* Abella builds and tests correctly execute on FreeBSD.
* Windows path separators and NTFS conventions are now correctly handled.


Changes in 2.1.0 from 2.0.8
---------------------------

### Reasoning-level modules

* Added `.thmod` files with one top-level `Module`/`End` block and
  optionally nested parameterized modules. Declarations are scoped by
  module and stored in `.thmodc` artifacts.
* Added `Import Module` with quoted files or in-scope modules/instances,
  aliases, positional type arguments, and `with` clauses for declared
  predicates and axiom items.
* `.thm` files and interactive input may define modules inline. These
  are local to the file or session and are not exported by `.thc`.
* Added `Show Module` to print module summaries at top level or inside
  proofs.
* `.thmod` files reject specification-logic sequents (`{ ... }`); inline
  modules in `.thm` files may use them.
* `abella_doc` now generates pages for `.thmod` files, highlights module
  commands, and links quoted `Import Module` targets to their pages.
* See `examples/modules/` for examples, and `examples/modules/README.md` for
  more documentation.

### Tacticals

* `tac1 ; tac2` runs `tac1` and then runs `tac2` on every subgoal it
  produces. If any part fails, the whole combination fails and leaves
  the proof state unchanged.
* `try tac` runs `tac` and keeps the current goal unchanged when
  `tac` fails, rolling back partial progress from compound tactics
  such as `try (split ; search)`.
* `tac1 || tac2` runs `tac1` and, only if it fails, runs `tac2`
  instead, rolling back anything `tac1` did.
  As in Rocq, `||` binds tighter than `;` and also tighter than
  the `try`/`repeat` prefixes, so `try tac1 || tac2` means
  `try (tac1 || tac2)`. Write `(try tac1) || tac2` for the
  other grouping.
* `repeat tac` (or `repeat n tac` for at most `n` iterations) runs
  `tac` on all resulting subgoals until it fails or stops making
  progress.
* Parentheses group tactical expressions, and `induction` and
  `coinduction` are not allowed inside tacticals.
* A tactical combination counts as a single command for undo.

### Abella Web

* Abella now has a web interface at:

    https://web.abella-prover.org

  The Abella source distribution contains the source code for Abella Web and
  the full instructions for running a local Abella Web server locally.
  See `web/README.md` for further details.
* Abella Web shows the Abella version beside the logo, matching the
  version reported in the prover's welcome message.

### Additions

* Added `--strict-stratification` to `abella` and `abella_doc` to treat
  stratification failures as errors. Abella Web exposes the same option as
  a saved preference. `abella_doc` also accepts `--strict-names` and
  `--strict`, forwarded to its `abella` runs; `make publish-doc` uses
  `--strict-names` so only name-clean proofs are published.
* Added `--warn-names` to `abella` to warn when a proof refers to a
  hypothesis or variable whose name came from the system rather than a
  user-supplied name hint. Added `--strict-names` to make those
  references errors, and `--strict` as a synonym for
  `--strict-names --strict-stratification`. Abella Web exposes the
  off/warn/error name mode as a saved preference.
* Naming hints now accept hint specifications such as
  `[!U !V H1 | !U H1 H2] : case H1`. Hints name variables and
  hypotheses per subgoal, support `!_`/`_` for system-generated names,
  and extend `intros` with variable hints. Nabla variable hints must use
  nominal constants such as `!n34`.
* Added dotless per-subgoal naming hints of the form `hspec =>`, such as
  `Hmem Hbch =>`, which rename the new variables and hypotheses of the
  current subgoal. They appear at the start of a subgoal (after any
  bullet) and override an outer per-subgoal (`[...] :`) hint. As in
  hints, `!_` and `_` leave a variable or hypothesis with a
  system-generated name.
* Added the `Axiom` command, which declares a theorem without requiring a
  proof. In batch mode, the axioms used are listed at the end of the run.
* Added the `compute` tactic for performing asynchronous computation on
  hypotheses. Detailed examples can be found in the `examples/compute/`
  subdirectory.
* Added the no argument form of the `clear` tactic that merely deduplicates
  the context, deleting later hypotheses that are the same as earlier
  hypotheses.
* Added the `fchain` tactic for performing forward-chaining using a given
  list of lemmas. The general form of the command is `fchain [d] lem1 lem2
  ...` where `lem1`, `lem2`, etc. are a list of lemmas and an optional `d`
  is a maximum depth (default: the number of lemmas). It will try to find
  all the *immediate* consequences of the lemmas from the hypotheses in
  scope, trying the lemmas from left to right and iterating up to the given
  depth. This is a branching tactic.
* Added Rocq-style subgoal bullets: `-`, `+`, or `*` (or longer
  runs of one of these characters) focus the next subgoal, and a
  nested bullet may not reuse an enclosing one. Tactics issued
  while no subgoal is focused fail with a hint naming the expected
  bullet. (#173)
* Added batch-mode debugging aids: `-q`/`--quiet` suppresses command
  echoing and progress messages; `--print-interactions` prints the
  sequents after every proof tactic as in interactive mode; `--skip`
  starts checking from a line number or theorem name, admitting
  earlier theorems and skipping earlier tactics (it is an error to
  start in the middle of a proof or to name an unknown theorem);
  `--only` behaves like `--skip` with a theorem name but stops after
  that theorem; and `--state-at` prints the proof state at a given
  line and exits. Skipped or partial runs never write `.thc`/`.thmodc`
  artifacts, though recursive imports still compile normally.
* Added the `abella_mcp` multi-session stdio MCP (Model Context
  Protocol) server for incremental proof checking, proof-state
  inspection, tactic probing, and theorem lookup, including
  theorem-scoped checking, interaction traces, and complete subgoal
  dumps. Sessions run in isolated worker subprocesses with bounded
  concurrency and automatic idle reaping, and proof failures are
  reported as recoverable structured results. See `README_MCP.md` for
  the tools, options, and diagnostics.

### Changes

* Hypothesis naming hints in `intros`, `:` and `=>` no longer repeat
  the final hypothesis name. ***BREAKING CHANGE*** (from 2.0.8)
  Write the final hint as `H*` to repeat `H` for any remaining
  hypotheses; otherwise extras get system-generated names (as if
  `_`). A `*` on a non-final hint is ignored.
* The `-i` flag is deprecated and does nothing; use a frontend such as
  Abella Web for interactive sessions.
* The `-c`/`--compile` option is deprecated and its argument is ignored; the
  compiled artifact is always placed in its default location. Abella has
  recursively invoked itself for multiple versions and this no longer makes
  sense.
* `Kind` and `Type` declarations may be repeated so long as the repeated
  declarations agree; inconsistent redeclarations are still rejected.
  (#139)
* Abella now requires Dune version 3.20 or later.
* Abella is no longer supported on ppc32 and ppc64. Please use Abella Web.
* `abella_doc` modernized with light/dark mode support.
* `abella_doc` now accepts `--verbosity` and forwards it to the Abella
  runs, so diagnostic messages can appear in the generated HTML.
  `--verbose` now sets verbosity to at least 2.

### Bugfixes

* `apply` now prevents capture on instantiation of `forall`-quantified
  variables in the lemma. ***BREAKING CHANGE*** (this changes the
  numbering of variables, even bound variables)  
  (#164, reported by @wikku)
* `Split` is less picky about the forms of generated theorems  
  (#161, reported by @wikku)
* File names in error locations were not correct  
  (PR #157, contributed by @wikku)
* Incorrect lambda-prefix for non-Llambda unification problems  
  (#155, report + fix by @wikku)
* `Import ... with` performs the replacements simultaneously. (#153)
* `Import ... with` no longer requires the replacements for declared
  predicates to be pairwise distinct: several declared predicates may
  be replaced by the same predicate. Replacing the same predicate
  twice is still an error.
* Abella now compiles with OCaml 5.5 (#166)
* Bound variable clash should be a unification error instead of failure
  (#168, identified and fixed by Matteo Manighetti @manmatteo)
* Left-unification no longer treats logic variables as constant-like, so a
  logic variable is not provably different from a constant. ***SOUNDNESS BUG***
  ***BREAKING CHANGE***
  (#170, reported by Dale Miller @ThatDaleMiller)
* Left-unification no longer lowers the timestamp of an eigen variable by
  renaming it, which could unsoundly let an earlier existential witness
  depend on it. ***SOUNDNESS BUG***
  (#171, reported by Dale Miller @ThatDaleMiller)
* Meta-right-unification now checks binder and operand types, so
  differently typed statements are not accepted as equal.
  ***SOUNDNESS BUG***
* Reasoning-level equality (`=`) can no longer compare terms whose
  types contain `prop`.
  ***SOUNDNESS BUG***
* Schematic type variables can no longer be instantiated with `prop`
  or a type containing `prop`.
  ***SOUNDNESS BUG***
* Meta-right-unification no longer leaks tentative type bindings from
  its binder compatibility check, and compares each body under that
  side's own binder type.
* Case analysis now reports generic instantiations instead of dropping cases.
* Type substitutions are now simultaneous, fixing swapped type parameters.
* `Split` now propagates the source theorem's tag: `Finished` (ordinary
  theorem), `Unfinished` (proofs containing `skip`), or `Axiomatic` (for
  `Axiom`s)
* Stratification checks now inspect defined predicates passed to declared
  higher-order predicates, and can be configured as hard errors.
* Subordination checks now reject new edges between separately closed types.
* Subordination checks now skip arcs whose target is a type variable,
  which carry no subordination information. (#144)
* Diagnostics and relative imports now use the real input file name.
* Compiled declarations now store declaration-local type parameters
  explicitly; existing `.thc` files are recompiled.
* Quantifier and abstraction binders named `n1`, `n2`, etc. are now
  rejected with a clear error, since those identifiers are reserved
  for nominal constants. (#120)
* Corrupt `.thc` and `.thmodc` artifacts are now reported as errors
  naming the file instead of crashing.
* Ill-typed applications, undetermined types, and dangling variable
  indices are now reported as clear errors instead of assertion
  failures, silent backtracking failures, or internal-bug reports.
* Unreadable inputs, failed artifact writes, and unexpected ends of
  file are now reported as clear errors. Out-of-range integer literals
  name the offending literal, and illegal-character diagnostics
  consistently report file and position.
* Definitional clauses now accept free nominal constants, matching
  `Theorem`/`Query` and specification-logic clauses behavior. Nominals
  in the head and body are elaborated as separate constants, so e.g.
  `p2 n1 := p1 n1` may give the two `n1`s different types. (#172)
* Splitting a bullet's tactics across `.` commands no longer drops
  pending bullet siblings, which could falsely complete a proof.
  ***SOUNDNESS BUG***
  (#174)
* `apply` no longer renames `forall` binders merely because their names
  coincide with a sequent variable, when that variable does not occur free
  in the binder's scope. This restores natural `with t = t` names under
  `--strict-names`. (#177)
* `intros !var` no longer corrupts a `forall` hypothesis when a binder's
  name collides with the new Eigen variable. (#178)
* Normalization no longer renames a binder because the same name occurs free
  in an unrelated sibling branch. (#179)
* Renaming during substitution now only considers substitutions for
  variables that actually occur free in the traversed formula, leaving
  inactive binders alone. (#180)
* `tac1 ; tac2` and `repeat` now normalize the subgoals they branch over
  before running the next tactic, so `search` and friends see
  object-level `pi` hypotheses. (#181)
* Tactical branches now keep their own bind states, so activating a
  sibling subgoal no longer clobbers the focused subgoal's variable
  instantiations. (#182)


Changes in 2.0.8 from 2.0.7
---------------------------

Possibly breaking changes

* Abella now uses [Dune][dune] instead of [ocamlbuild][ocamlbuild].  
  (#138, additional contributions: Chase Johnson)
* The command line for the `abella` command has slightly changed.
  - The old `-v` option is removed; use `--version` instead.
  - The old `-nr` option is removed; use `--non-recursive` instead.
* In batch mode, Abella always produces `file.thc` from `file.thm`.
* Abella's parser changed from [ocamlyacc][ocamlyacc] to [Menhir][menhir]
* Abella's annotation mode (`-a`) now produces annotations in JSON format
  instead of in HTML fragments. The JSON schema should be seen as
  experimental for now and subject to change in the future.
* Abella's dependency generator option (`-M`) has now been moved to
  a separate program (see "Additions" below).

[dune]: https://dune.build
[ocamlbuild]: https://github.com/ocaml/ocamlbuild/
[ocamlyacc]: https://v2.ocaml.org/manual/lexyacc.html#s%3Aocamlyacc-overview
[menhir]: http://gallium.inria.fr/~fpottier/menhir/

Additions

* **Documentation Generation (`abella_doc`)**: There is now a special program
  called `abella_doc` that can be used to convert a collection of Abella
  sources into HTML pages that resemble the Abella examples on the
  web-site: https://abella-prover.org/examples/
  
  Run `abella_doc --help` for usage instructions.
* **Dependency Generation (`abella_dep`)**: There is now a special
  program called `abella_dep` that can be used to generate a
  `Makefile`-based dependency graph. Executing `make` on that
  `Makefile` will recompile all the Abella sources specified to
  `abella_dep`. This `Makefile` can be used in parallel (i.e., `make -j`)
  mode.
* Mention that a proof contained "skip" during interactive mode, and a
  summary of skipped theorems in batch mode.  
  (#137, reported by Farah Al Wardani)
* The `types` flag when set to `on` will now print the types of
  quantified variables as well.


Bugfixes

* Automatic compilation in `Import` statements now does not clobber existing
  partial compilation results. This improves the support for multiple runs
  of Abella in parallel using the same source files.
* The *first* Type or Kind declaration was accidentally being added to
  the specification signature.  
  (Identified by Farah Al Wardani, @innofarah)
* Unification of reasoning-level formulas attempts type unification instead
  of assuming ground types.
  (#143, reported by @RandomActsOfGrammar)
* Hypothesis name hints that match generated hypothesis names should update
  the generator count.
  (#145, reported by Todd Wilson @lambdacalculator)
* Apply with unknowns now requires each computed subgoal to fully instantiate
  logic variables. ***SOUNDNESS BUG***
  (#146, reported by @Chen-PL, @jiangsy)
* Apply with unknowns now undoes variable instantiations on failed search
  for generated logic variables. ***SOUNDNESS BUG***
  (related to #146)
* Definitional clauses with higher-order parameters now trigger a
  non-well-formedness warning because they can be used to prove `false`.
  ***SOUNDNESS BUG***
  (#147, discovered by Sebastiaan Joosten, reported by Gopalan Nadathur)
* Backchaining specification clauses now respects subordination when raising
  newly introduced variables.


Changes in 2.0.7
------------------

This release adds no functionality, but fixes a number of minor bugs. It also
makes Abella compilable with OCaml versions 4.08.0 and higher.


Bugfixes

* Import statements with file paths containing . no longer break
  the HTML exporter
* Quote filenames when making shell calls  
  (#115, reported by @JimmyZJX)
* Asserting trivial facts incorrectly left variables instantiated  
  (#113, reported by Jinxu Zhao)
* Fully check that types are well-formed  
  (#128, reported by @RandomActsOfGrammar)
* Case for async object sequents should normalize before clause selection  
  (#129, reported by Guillaume Melquiond)
* Monotone for backchaining sequents should preserve backchaining  
  (Related to #129, formally justified by conjunct 2 of logic/hh_meta.thm)


Changes in 2.0.6 from 2.0.5
---------------------------

Additions

* The schematic polymorphism branch has been merged.

  You can read more about it here:

     https://abella-prover.org/schm-poly/index.html

  Thanks to Yuting Wang and Gopalan Nadathur for developing the theory
  to match the implementation by Yuting.


Tweaks to existing functionality

* Polymorphic definitions and theorems in the style of version 2.0.5
  are now recast in the style of schematic polymorphism in 2.0.6.
  There should be minimal user-visible impact.


Bugfixes

* Confusing nominal and other constants in eta-contraction
  #110 (Reported by Yuting Wang)
* Permutations of nominal constants in equivariant
  matching failed to respect types.
  #107 (Reported by Matija Pretnar)
* Error in renaming of bound variabls in metaterms.
  #106 (Reported by Yuting Wang)
* Incorrect pretty-printing of `(pi x\ p x)`.
  #104 (Reported by Dan DaCosta)


Changes in 2.0.5 from 2.0.4
---------------------------

Additions

* Added support for (first-order) polymorphic definitions. Definitions
  such as the following are now accepted.

        Define fresh : A -> B -> prop by
          nabla x, fresh x M.

  In every use of the definition, the type arguments are implicitly
  instantiated. The type-checking *for* such definitions is identical to
  taking all the unbound variable names and quantifying them on the outside.
  In other words, for the above definition, the behavior of type-checking is
  the same as if there were:

        Kind A,B  type
        Define fresh : A -> B -> prop by
          nabla x, fresh x M.

  Once such a definition is type-checked, the defined symbols are added to
  the signature as new polymorphic constants, in a vein similar to the `pi`
  constant. Whenever it is used, the type arguments are implicitly
  instantiated based on the types of the arguments.

* Added support for (first-order) polymorphic theorems. A theorem such as
  the following is now accepted.

        Theorem prune[A] : forall E L, nabla (x:A), member (E x) L ->
           exists F, E = x\ F.

  The `A` here is a type parameter, which must be distinct from the other
  basic types in scope. To use such a theorem, you *must* supply enough
  arguments. An example:

        Theorem bar : forall E G, nabla (x:tm) (y:ty),
           member (E x y) G -> exists F, E = x\ y\ F.
        intros.
        apply prune[tm] to H1.
        apply prune[ty] to H1.
        search.


Tweaks to existing functionality

* The syntax for quantifiers now allows for multiple bound variables of the
  same type. Example:

        /* Type p i -> i -> prop. */
        forall (x y : i) (f g : i -> i), p (f (g y)) (g (f x))

* The `apply` tactic now takes an optional numerical argument that defines
  the search depth for automatic searches performed for omitted arguments. A
  bound of 0 means that no searches are attempted.

* The `abbrev` and `unabbrev` tactics now both take a list of hypotheses to
  (un)abbreviate. The display of abbreviations has also been compressed.

* Error messages in interactive mode are printed to stderr in addition to any
  other output file specified with `-o`.

* The `monotone` tactic now accepts hypothesis naming hints. (#91)

Bugfixes

* Query was broken since 2.0.4-beta2.  
  (#69; reported by Ahn Ki Yung)
* Backchain now correctly takes into account inductive restrictions  
  (#70; reported by Ahn Ki Yung)
* Search now correctly raises eigenvariables over support  
  (#71; reported by Morten Rhiger)
* Undo/ProofGeneral now handles `abbrev` and `unabbrev` correctly.
* Do not normalize object sequents except when they occur shallowly
  among the assumptions or goal. Deep normalization is unsound.  
  (Reported by Dale Miller)
* The `apply` tactic was invalidly raising guessed instances over
  nominal constants that already occur in the body of the lemma.
  (#96; reported by Ahn Ki Yung and Alwen Tiu)


Changes in 2.0.4 from 2.0.3
---------------------------

Possibly breaking changes

* The `search` tactic has the same error handling behavior in interactive
  and non-interactive modes, functioning like a failed tactic in both cases
  if no subgoals were closed.
* The character `&` can no longer appear inside the names of identifiers.

Additions

* Added support for specification-level conjunction, written using `&`.

* Added a new tactic form:

        search with <witness>.

  This tactic runs the search command with a given search witness. To see
  these witnesses, run any of the other search forms with:

        Set witnesses on.

  The witness string that is printed can then be used to replay the exact
  same search. There is no backtracking involved with witness strings.
  Hence, the replay will tend to be a lot faster.

  Witnesses have the following grammar:

        witness ::= true | =
                  | left witness | right witness
                  | split(witness,witness)
                  | apply hyp
                  | intros[id1, ..., idn] witness
                  | exists[id1=term1, ..., idn=termn] witness
                  | unfold(id,n,witness1,...,witnessn)
                  | (witness)
                  | *

  The last witness form stands for a place-holder so you can give partial
  witnesses to search. In fact, the default search tactic is identical to:

        search with *.

  Please use this feature sparingly, and only when building proofs. After
  you are done with the proof, delete the "with" statements. These witnesses
  will NOT be portable across different versions of Abella, as they are very
  particular to the "search" tactic implementation.

* Added a new tactic form for `backchain` and `assert:

        backchain <num> <hyp_or_lemma>.
        assert <num> <formula>.

  where the `<num>`, which is optional, can give a depth bound to the search
  that is automatically attempted on generated goals. Give it a depth of 0
  if you want to prevent searching. The default value is the value of the
  search_depth flag.

* Added a new command line flag `-f` that takes a comma-separated list of
  key=value pairs and initializes the flags based on them. For flags that
  can be set to `on`/`off`, you can just use the key and it means to set
  them to `on`. For example, `-f subgoals=off,witnesses` sets `subgoals` to
  `off` and `witnesses` to `on`.

Tweaks to existing functionality

* Import declarations automatically compile if needed. An explicit Makefile
  is very rarely needed any more.
* The `exists` and `witness` tactics now take a comma-separated list of
  existential witnesses. Each witness can also be of the form `<id> = <term>`
  which selects a particular existential variable to instantiate. Without
  the `<id> = ` part it always instantiates the first variables.
* The `induction` tactic can now traverse an arbitrary sequence of `forall`,
  `nabla`, and `->` connectives when finding the induction argument.
* The `search` tactic now does a small amount of asynchronous reasoning
  for newly created hypotheses (e.g., reducing pattern equations).

Experimental changes (may be changed or removed in the future)

* Added limited support for predicate instantiation during import. The form

        Import "thmfile" with id1 := defid1, ..., idn := defidn.

  performs an import as usual, but any undefined predicates id in "thmfile"
  are instantiated with defined predicates defid. An undefined predicate is
  declared as usual with:

        Type id  T1 -> T2 -> ... -> Tn -> prop.

  It remains illegal to import a thm with undefined predicates without
  giving the predicate instantiations.

* Added a new "extrusive" tactic form `clear ->` that can be used to do the
  opposite of the `intros` tactic, i.e., `intros H1 ... Hn` is opposite to
  `clear -> Hn ... H1`. Variables can also be extruded in this form and they
  universally close the goal with respect to the variable if the variable is
  not free in any hypothesis.

* Extended the `subgoals` flag to take a _subgoal specification string_
  argument that can be used to fine tune the subgoals to display. As an
  example, the invocation:

        Set subgoals "0[0];1[2];2[3];3;4[10]".

  instructs Abella to show 0 additional subgoals at depth 0, max 2
  additional subgoals at 1, max 3 additional subgoals at depth 2, all
  subgoals at depth 3, and max 10 subgoals at depth 4. The depths need not
  be given in order, and any omitted depths display the default number of
  subgoals. The default flags `on`, `off`, and an _unquoted_ number have the
  following meanings:

  * `on` : the same as `"0[∞];1[∞];…"`
  * `off` : the same as `"0[0];1[0];…"`
  * `n` : the same as `"0[0];̣…;n-1[0];n[∞];n+1[0];…"`

Bugfixes

* Annotation mode (-a) output is no longer printed in other modes
* Import statements can now be undone as well from ProofGeneral
* Importing .thcs made with a different Abella binary will now print an
  error message instead of causing a segmentation fault (#39)
* Importing from different directories now works correctly
* Multiple occurrences of a single variable in a binding list is now
  correctly rejected. (#56)
* Better error messages. (#64)

New examples

* Bisimulations relating the π-calculus and the λ-calculus
  (contributed by Horace Blanc and Beniamino Accattoli)
* Type-preservation of Curry-style System F
  (contributed by Ahn Ki Yung)


Changes in 2.0.3 from 2.0.2
---------------------------

Potentially breaking changes

* Removed ~ and != notations (introduced in 2.0.2, and unused by anyone as
  far as I know). A general notation support may be considered for Abella
  in the future. Meanwhile, we prefer simplicity and predictability.


Additions

* The unfold tactic has an optional argument, "(all)", that produces a
  disjunction of all solutions to the matching problem of the conclusion of
  a subgoal and its relevant (co)definition. The disjuncts are produced in
  the same order as the clauses, but if a single clause has multiple ways to
  match the head then the disjuncts for that clause are in some unspecified
  order (that depends on the details of the unification algorithm).
* The following tactic forms have been added:

      apply *H to ...
      apply ... to ... *H ...
      backchain *H
      cut *H ...
      cut ... with *H
      inst *H with ...
      monotone *H with ...

  In each case, if H names a hypothesis, then the tactic consumes the
  hypothesis (like the clear tactic). Note that if hypothesis hints are
  given, then these hints are used *after* consuming the hypotheses. Thus,
  if one writes:

      foo : apply lem to *foo bar baz.

  then the hypothesis named foo is effectively *replaced* with a new
  hypothesis named foo that is the result of applying the lem to the old foo
  and the other arguments.
* Optional semi-colon allowed before the first clause in a definition or
  co-definition block.
* Variable renaming can overwrite old variables that have already been
  instantiated.
* The clear tactic can also remove instantiated variables.
* The settable option "types" displays the types of variables in subgoals

Internal changes

* The parser has stronger checks to enforce the lexical convention that all
  identifiers matching n[0-9]+ are nominal constants.
* Most user-visible error messages have been made a bit more precise and
  informative.

Bugfixes

* Abella now builds on versions of OCaml between 3.12.1 and 4.01.0
  (inclusive) again.
* Unfolding named clauses now raises clauses over the support of the goal
  and existentially closes over residual logic variables (soundness bug
  introduced in 2.0.2) (#33)
* Unfolding named clauses whose heads do not unify with goal now causes
  failure instead of success. (soundness bug introduced in 2.0.2)
* Web-page generating scripts properly handle proof syntax changes since
  version 1.3.5.
* The toplevel now prints tactics using the same syntax as in proof scripts.
* The apply tactic can now apply lemmas that do not have a forall prefix.
* In the Query command, fresh logic variables are allocated to be
  independent of existing capitalized identifiers in the query. This
  prevents the generated solutions from appearing to be non-idempotent.

New examples

* The process calculus examples have been re-organized. There are now two
  medium sized new developments of the meta-theory of bisimulation-up-to
  techniques for CCS and the pi-calculus.


Changes in 2.0.2 from 2.0.1
---------------------------

Potentially breaking changes.

* Constants with names matching n[0-9]+ are forcibly treated as nominal
  constants. This fixes a unsoundness due to ambiguous parsing of such
  constants in proofs.
* The tactic "exists" now has a synonym: "witness". This adds "witness" to
  the list of keywords.

Additions

* Specification language now supports <= in addition to =>
* Binders are printed using variable naming hints from the source instead of
  in a normalized form (x1, x2, etc.)
* Can unfold the nth clause of an inductive or co-inductive
  definition block using "unfold n".
* Can name clauses in the specification (in .mod files) using a comment of
  the form %:nm: right before a clause. There must be a single Abella
  identifier and no spaces between the two :s.
* Can unfold a specific clause named "nm" of a specification using "unfold
  nm".
* New flag "instantiations" shows variable instantiations at the top of a
  subgoal.
* New notation "~ F" for "F -> false".
* The backchain tactic now allows backchaining formulas that are not
  prenex-quantified implications. The "head" of the backchained formula is
  interpreted as any formula that is not an implication.
* The rename tactic has been extended to also allow renaming variables, with
  an identical syntax.

Internal changes

* Terms and meta-terms now have pretty-printer with a plugin architecture
  for future extensions.

Bug fixes

* The exists/witness tactics now rename to avoid capture (#22)
* Raising over nominal constants in spec. sequents raises over the support
  of the whole sequent rather than just its conclusion.
* Normalizing of binders now avoid capture (#23)
* Instantiated variables are no longer printed in the variables list of a
  sequent.
* Higher-order definitions have a stricter stratification check that
  complains both about actual and potential unsound definitions.
* The subordination checker now does not complain about invalid subterms for
  types that have not been explicitly Closed.
* The rename tactic cannot rename lemmas (i.e., theorems proved earlier)

New examples

* Formalization of the meta-theory of higher-order HH using only the
  reasoning logic of Abella (examples/logic/hh_meta.thm).


<!-- Local Variables: -->
<!-- mode: markdown -->
<!-- fill-column: 76 -->
<!-- End: -->
