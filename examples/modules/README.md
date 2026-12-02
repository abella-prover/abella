Reasoning-Level Modules
=======================

Abella supports reasoning-level modules in `.thmod` files and inline
in `.thm` files. A module declares a parameterized namespace of kinds,
constants, predicates, definitions, and theorems:

```text
Module List[T].
  Kind lst type.
  Type lnil lst.
  Type lcons T -> lst -> lst.
  Type contains T -> lst -> prop.
  Axiom head : forall (x:T) (xs:lst), contains x (lcons x xs).
End List.
```

The top-level module name must match the file basename. Nested modules
use the same `Module`/`End` form and may have their own type parameters.
Module parameters are schematic type variables and are not exported as
items; internal `Kind` types are generative and fresh in every
aliased instance.

A `.thm` file, or interactive input, may also define modules directly.
Such modules are local to that file or session and are not exported by
the `.thc` artifact:

```text
Module Counter.
  Kind counter type.
  Type zero counter.
  Type succ counter -> counter.
  Type positive counter -> prop.
  Axiom one_pos : positive (succ zero).
End Counter.
```

Use `Show Module` to print a module summary:

```text
Show Module Counter.
Show Module C.
Show Module "List".
```

The first form shows an in-scope module, the second an imported
instance, and the third a module loaded from a `.thmod` file. The
summary prints kinds, types, definitions, axioms, and theorem
statements without proofs.

A `.thm` file imports a reasoning module with `Import Module`:

```text
Kind nat type.
Import Module L = "List"[nat].
Import Module L2 = "List"[bool].
```

A quoted target names a `.thmod` file without its extension. A type
argument list is required for a parameterized template, in the order of
its parameters.

An unquoted target names a nested module or an existing instance in
scope. An instance is already instantiated; supplying brackets to it is
an error.

Aliased and unaliased imports
----------------------------

With an alias (`L = ...`), items are available under the prefix `L.`
(such as `L.contains`, `L.lcons`), and `L` is registered as an
imported instance. The alias changes only the import prefix; it does
not change the target's keys. Each aliased instance gets distinct
internal `Kind` types, while parameter occurrences are replaced by the
supplied type arguments. An instance may itself be used as an import
target (without brackets), and nested instances are reached through
dotted prefixes (such as `N.I.inner`).

Without an alias (`Import Module "List"[nat].` or
`Import Module Counter.`), items are imported directly into the current
environment without a prefix, and no instance is registered. This
unaliased (anonymous) form is convenient for composing theories inside
a module and for using a theory at the top level of a `.thm` file.
Type arguments and `with` clauses work as usual.

An unaliased import fails on collisions instead of overwriting them:
if any imported item already exists in the current environment, the
whole import is rejected and nothing is installed. Identical
declarations are merged rather than reported as collisions, so diamond
imports work:

- An identical `Kind` declaration is skipped.
- An identical declared `Type` (same type scheme) is skipped.
- An identical `Define` (same flavor and clauses, up to permutation
  of its type parameters) is skipped.
- An identical `Theorem`/`Axiom`/unfinished theorem (same statement,
  up to parameter renaming) is skipped, computing the least upper
  bound of the proof statuses: `Unfinished < Finished` and
  `Axiomatic < Finished`. A finished proof therefore discharges an
  earlier axiom or unfinished theorem of the same statement, and the
  stored tag, the axiom/unfinished lists, and the compiled content
  are upgraded together. `Unfinished` and `Axiomatic` are
  incomparable, so mixing those two for the same statement is still a
  collision.

Any other duplicate `Kind`, constant, predicate, definition, or
theorem/axiom name is an error. Collision checking happens before
anything is installed, so a failed import leaves no partial items
behind.

A `with` clause maps declared predicates and axiom items:

```text
Import Module E = "Eq"[nat] with
  eq := nat_eq,
  refl := nat_eq_refl.
```

Mapped predicates are removed and their values are not re-exported.
Mapped axioms become aliases carrying the value's tag. Unmapped
declared predicates and axioms remain as keys and may be mapped by a
later aliased re-import. Key names are relative to the target,
including dotted names for modules the target imported. In an
unaliased import, mapping a key to itself is a no-op: the key's own
declaration is dropped since the value is already in scope.

Compiled artifacts
------------------

In batch mode, the compiled version of `file.thm` is saved to
`file.thc` and the compiled version of `file.thmod` is saved to
`file.thmodc`, next to the source file.

Inside a module, `Specification`, ordinary `Import`, `Close`,
`Suspend`, `Quit`, and `Abort` are not allowed. Declared predicates
may not have `prop` in an argument position, and stratification
findings are hard errors. A `.thmod` may not use specification-logic
sequents (`{ ... }`); a module defined inline in a `.thm` may use
them.

Reasoning-module examples
=========================

Positive examples:

- `List.thmod` and `ListUse.thm`: a parameterized list theory imported
  at two element types.
- `Box.thmod` and `BoxUse.thmod`: two instances of a module with an
  internal `Kind`, showing distinct internal types.
- `Nested.thmod` and `NestedUse.thmod`: a nested parameterized module.
- `Eq.thmod`, `EqUse.thmod`, and `EqUseDecl.thmod`: an abstract
  predicate and axiom mapped to defined and declared predicates and
  theorems/axioms.
- `PropKey.thmod` and `PropKeyUse.thmod`: zero-argument predicate keys.
- `Keys.thmod` and `KeysUse.thmod`: unmapped keys and an aliased
  re-import.
- `ShowModule.thm`: inline and imported module summaries, plus a
  summary loaded from a `.thmod` file.
- `test/modules/EdgeClosed.thm`: a closed-type subordination failure
  during an import of an inline module.

`test/modules/errors/` contains examples that should fail: higher-order
declared predicates, polymorphic value mismatch, unfinished axiom
values, internal-type keys, and axiom statement mismatches.

Run everything from the repository root:

```sh
bash examples/modules/run.sh _build/default/bin/abella.exe
```

The script compiles dependencies in order, checks the expected errors,
and leaves `.thmodc`/`.thc`/`.out` files next to the sources. Remove
them afterwards (`git clean -fdx examples test/modules` also works) so
that `dune runtest` starts from a clean tree.
