# gen-inspect — agent sheet

The library that interrogates a **materialized gen graph**: which nodes exist and of what kind, which
edges are declared, which a rule program produced and **why**, and what reaches what.

It implements **no semantics** and **never evaluates**. Every fixpoint goes through gen-scope, the
sole evaluator (ADR-0006); this library READS a model an evaluator already produced. That is what
makes the conformance true by construction rather than by inspection.

## The published surface

The library is a function of its injected substrate: `import ./lib { prelude, graph, select, scope, program }`, with `program` gen-program APPLIED. The root is published **UNAPPLIED** (`flake.nix`'s output is `lib = import ./.;`), which
is the framework-stratum convention — the hub applies it verbatim through `gen/lib/hubSubstrate.nix`,
so an APPLIED output here would abort every hub evaluation with `attempt to call something which is not a function but a set`.

```json
[
  "astToSelector",
  "checkQuery",
  "compile",
  "diff",
  "evalQuery",
  "evalWitnessed",
  "fromGraph",
  "graphSubject",
  "materializeIr",
  "mkInspector",
  "parseSql",
  "render",
  "reservedNames",
  "selectIr",
  "tokenize",
  "verdicts"
]
```

`ci/tests/surface.nix` asserts that block against the library's own `attrNames`.

**Argument shapes** (options first and closed, configuration before the subject,
the subject last). `graphSubject { kind ? "vertex"; } { nodes; perLabel; }` and `fromGraph` (the same
two steps, materialized) take a closed options step and an open graph record (an extra field is
admitted), which refuses `kind` by name when it is given there instead of the options. `verdicts { model; declarations; } atoms` and `diff { before; after; }` take one closed record. These four are
the record-taking doors (`ci/tests/doors.nix`). The rest are positional: `compile ast ir`, `checkQuery ast ir`,
`evalQuery ast tables`, `selectIr genSelect selector ir`, `astToSelector aliases expr`, `materializeIr subject`, `mkInspector subject`, `parseSql text`, `tokenize text` and `render.json ir`. `render.mermaid` and `render.dot` take a closed options set
first, `render.<r> { direction?; shapeOf?; labelOf?; nest?; } ir` (`{ }` is the default picture), so
the positional `render.<r> ir` is refused by name.

## The modules

- **`materialize.nix`** — the IR contract, and its one construction. `origin` is built here from
  the subject's declarations × `model.verdict`, because gen-scope's `provenance` is a
  **condensation-depth stamp** and not per-atom provenance. Its rule edges are gen-program's
  `(ruleEdges model declarations).reached`, never a parsed atom, so an UNDEFINED head refuses by
  name (gen-program's refusal). Carries three doors of its own: the missing-field refusal, the
  reached-edge-with-no-IR-edge refusal and the mint door (an included gen-program `promote` head
  is a node read from the subject's required `minted`, the caller's mint output; a minted node set
  that is not exactly those heads, or a node or edge of the wrong shape, is refused by name rather
  than drawn or dropped; Doors 12–17, a shape door only). The subject's `model` is gen-program's result record
  (`program.model`), not a gen-scope solve record: a solve record is refused by gen-program's door
  and the refusal passes through (`tests-error.nix`, Door 11). A node's own `name`/`kind` is checked
  in the queryable projection (`checkedColumn`): a string equal to the canonical id/kind serves, any
  other copy is refused by name where the column is read, and nothing is forced where it is not.
  The `withdrawn` field and table are gen-program's `(ruleEdges model declarations).declined`, the
  false set less any key that is an edge of the IR, never `candidates − reached` (which lists an
  included promotion's incident edges); a withdrawn edge enters no edge field, fold or renderer.
  The `adjudication` field is the model's own ADR-0020 record (`model.adjudication`) under the key
  `model`, or `{ }` when the model records none (a graph subject); the `adjudication` table is that
  one row plus `valuation` (`two-valued` iff `contested == 0`). It is a statement about the whole
  program, not a false set, so it is ordered and limited like any table; `i.query` refuses it (no key
  derives it) and an IR′ carries none (defaulted, reversible). A register kind named `edge`, `withdrawn`, `adjudication` or
  `reaches` is refused by name.
- **`verdicts.nix`** — one record per asked atom of a gen-program result record: `true`, `false`,
  `undefined` or `withheld`, read off `resolve`'s flag and the model's partitions, never `included`.
  Derivations are `materialize.nix`'s `witnesses` over the atom's own model rules; node ids come from
  declarations whose rule is in the model. It builds no IR, so it answers where `ruleEdges` refuses.
- **`diff.nix`** — membership and recorded origin between two IRs, by identity. It forces each
  operand's `origins`, where `materializeIr`'s refusals live, and catches nothing.
- **`extras.nix`** — gen-prelude plus the seven names the copied parser needs. **Not nixpkgs `lib`.**
- **`sql.nix`** / **`executor.nix`** — COPIES from `gen-scope/examples/sql-schema` at gen-scope
  `675d9f3`, each with an origin header naming the source md5 and the whole diff. An example is not
  published surface and a second root input to reach one is what ADR-0037 forbids.
- **`compile.nix`** — the three-route rule and the PROGRAM ROUTE: `reaches` grounded per FROM/JOIN
  occurrence as gen-program declarations and solved on gen-scope's engine, handed to the executor as
  a table; `why` (one-step, body-checked witnesses) and its dual `whyNot` (one-step refutations, each
  rule's unusable literals, VGRS 1991 Def 3.1; an atom that holds and a `dst` outside the relata are
  refused by name); the permanent path-enumeration refusal.
- **`sql.nix`** refuses by name an aggregate (`COUNT(…)`) and any text after the query (`GROUP BY`,
  `HAVING`), which it once dropped at exit 0; **`executor.nix`**'s `evalQuery` refuses `ORDER BY` and
  `LIMIT` over `withdrawn` (the false set is listed, never ordered).
- **`door.nix`** — unknown table, unknown column, unknown label, kind and `via` value, unknown `src`
  on a `reaches` query, unknown or duplicate qualifier (a FROM/JOIN item's qualifier is its alias,
  else its table name).
- **`select.nix`** — `selectIr genSelect selector ir` → IR′, carrying origins forward.
- **`render.nix`** — mermaid, dot, JSON. Reads the IR, never the scope.
- **`inspector.nix`** — `mkInspector scope → { facts, select, query, show, kept, parse, render, why, whyNot }`.
  `query` is the witness-bearing SPJRU entry (`executor.evalWitnessed`; ORDER BY, LIMIT, LEFT
  JOIN, the `withdrawn` and `adjudication` tables in any position and a projected `witness` column refused by name, naming `show`); `show` is the display entry (`executor.evalQuery`, no
  witness); `kept` is the IR′ restricted to the keys a result's witnesses name.

## Invariants a change must not break

- ★★ **The dynamic label set is the declarations' own labels, never a literal.** A hand-kept list drops
  every derived edge whose label is not on it, with **no diagnostic**. In the example fleet
  `enrolled` is both a declared and a derived label, so a literal `[ "rings" ]` loses a true edge at
  exit 0. The door that catches it is `unrepresented` in `materialize.nix`.
- ★★ **A witness is body-checked, never head-matched** (Van Gelder, Ross & Schlipf 1991 Def 3.3). A
  head match alone reports a rule whose body is FALSE in a field named `fired`. ONE construction,
  `witnesses` in `materialize.nix`, serves the rule program and the `reaches` query program; the
  caller supplies the rule filter (`bodied` for edge and promotion derivations, none for the query program).
- ★★ **`reaches` pushdown is PER OCCURRENCE and prunes, never decides.** The executor binds each
  FROM/JOIN item separately and merges a joined row as `left // right`, so an unqualified column
  would bind to the right-hand item; `executor.nix` refuses an unqualified column two items carry,
  an unqualified `ON` column no item in scope carries, `SELECT *` over shared columns, a `*` inside a
  column list and a duplicate output name by name. Grounding one table for every
  occurrence answers WRONG at exit 0. `ci/tests/program.nix` holds the parity cells (pruned =
  unpruned) and the refusal of the ambiguous form.
- ★★ **The `reaches` relata domain is node ids ∪ every edge endpoint**, and it is both gen-program's
  `frozen` set and the rows' `dst` domain. Node ids alone refuse a closure crossing a dangling
  endpoint the IR admits, and a widened `frozen` alone drops that endpoint from the rows.
- ★ **C2's recursion cell needs a depth-≥2 question in the ADMITTED state.** Every depth-1 question,
  and (`*`, hemony) withdrawn, reads green against a one-hop route with no recursion in it.
- ★★ **An edge key and a `reaches` atom are JSON lists, never colon-joined.** `keyOf` is
  `builtins.toJSON [ label src dst ]` and an atom is `builtins.toJSON [ "reaches" via src dst ]`;
  a joined string lets an id containing `:` forge another edge, and `why` refuses a string that is not
  a JSON list. `ci/tests/keys.nix` holds the colliding pair.
- ★ **`origins` stays a FIELD of the IR, not a derived accessor.** Gate 3 needs provenance to survive
  `selectIr` and `compile`; a derived accessor closes that seam.
- ★ **`derivations` is a LIST and `fired` is per-derivation.** Recursion produces multiply-derived
  atoms by construction, so an origin holding one rule freezes an IR that cannot carry the program
  layer's own output.
- ★ **The `fired` tuple carries NEGATIVE literals.** Dropping them would make why-not unbuildable
  without an IR change.
- ★ **`deepSeq`, not `seq`, in the door.** `builtins.seq` over a checked-name list forces the list to
  WHNF and not one element — a refusal that refuses nothing looks exactly like a working one.
- ★ **Force the whole IR, do not count it.** `builtins.length` forces the list spine and not one
  origin, so a stray-atom build reads its full edge count at exit 0 under a count assertion.
- ★ **The library reaches no nixpkgs `lib`.** `ci/tests/purity.nix` enforces it over `lib/**` plus
  the root `flake.nix` and `default.nix`.
- ★ **No den or fleet vocabulary at kind, label, option or error position** (ADR-0035).
  `ci/tests/conformance.nix` enforces it, POSITION-SCOPED and comment-stripped — a bare word sweep
  over the same correct tree reads non-zero, which is ordinary English in prose, and a cell written
  on the bare predicate reds against a conforming build.

## The gen-program dependency

★★ **A MEMBER DEPENDING ON AN UNAPPLIED MEMBER TAKES IT APPLIED, AND ITS SHIM DEFAULT NAMES ITS
SIBLING FORMALS** — the pattern, first instanced here. `default.nix`:
`program ? inputs.gen-program or (import (src [ "gen-program" ]) { inherit prelude scope; })`. The
`dep` form (`import (src segs) { }`) would self-fetch gen-program's own locked gen-scope, a second
substrate instance in one evaluation (ADR-0008 §1). `program` is in `deps`, so the eager boundary force
reaches it.

★ **Two gen-program instances on the STANDALONE path, one on the hub's flake path.** Standalone,
the default above builds one on this root's `prelude`/`scope`, beside the roster's own. Through the
hub, the substrate fold hands gen-inspect the roster's applied `program`. That second instance is the
standalone-path class the hub's substrate work already deferred; it is not new here.

★ **Until the hub injects `program`, the hub's flake path reaches this library through the standalone
default too**: the hub applies the root with its four substrate keys, and the fifth falls back to the
sibling-formal default. The default is what keeps every hub consumer green until then.

Deferred: planted violations across every cell, an E = G census over every node and label, witness
completeness, a well-founded proof-tree `why` and a stage-indexed refutation tree for `whyNot` (both
need engine stages), a partition census (labelled edges = reached ⊎ withdrawn), a cost census for the
unconstrained relation, a `TERMINOLOGY.md` census, picture fidelity against the built svg, and a
staleness enforcer for the copied parser.

## Tests

```
nix develop ./ci --command ci                # the cells, per cell, guarded
nix develop ./ci --command ci --tests-error  # the refusals, asserted by message, guarded
nix develop ./ci --command ci --tests-process  # cost, one evaluator process per reading
nix flake check ./ci                    # the suites, through the batch asserter; unguarded
nix-unit --flake ./ci#tests             # the same cells, per cell; unguarded
nix-unit --flake ./ci#testsError        # the refusals, asserted by message; unguarded
cd ci && nix fmt -- --ci
```

`ci` refuses when anything under a declared read root is unknown to git — any extension or name,
`_`-prefixed included — and the remedy is `git add` or a move. The unguarded forms read a
git-filtered copy of the tree, so an untracked cell is silently absent and the run stays green.

★ **Read the asserter's own count, not the nix-unit summary.** nix-unit collects only `test`-prefixed
attrs while `checks.default` forces ALL of `flake.tests`; a repo whose cells are not test-prefixed
reports a green that asserts almost nothing. Both figures agree here, and a change that makes them
disagree has added a cell nix-unit is not running.

★ **Both nix-unit planes.** `./ci#tests` alone silently omits every by-name refusal cell, which reads
as a clean green.

★★ **`ci/flake.lock` PINS gen-harness AT THE REVISION THE WHOLE ROSTER PINS**, and the alignment is
load-bearing rather than incidental. The hub's `pin-coherence` check uses gen-harness as its LIVE
POSITIVE CONTROL — "pinned by every member and at one revision" — and gates on that control, not on
the coherence reading itself, which ships observe-only. A gen-harness here that the roster does not
share turns the hub's own control incoherent and reds the hub. The check list is whatever that
revision's `mkCi` ships; read it with `nix eval ./ci#checks.x86_64-linux --apply builtins.attrNames`
rather than from this file.

★ **`ci/` declares no hub input.** The hub pins this repository, so a `github:sini/gen` input here is
an oracle-graph cycle (ADR-0037). The entry-path agreement cell is the hub's own, `hub-entry-agreement`
in the hub's ci.

## What this library is NOT

<!-- gen-citations:begin -->

- **It never evaluates.** Every fixpoint goes through gen-scope, the sole evaluator (ADR-0006).
  This library READS a model an evaluator already produced and computes none of its own — which is
  also why `reaches` is a gen-program declaration set solved by gen-scope rather than a local walk.
- **It defines no substrate vocabulary** (ADR-0035). Its kinds, labels and error text are invented
  end to end, and `ci/tests/conformance.nix` is the position-scoped scan that says so, with the
  unstripped origin alias table as its firing control.
- **It gives the rule edge no second structure.** ADR-0012: the dynamic edge joins the ONE edge
  list and is told apart by its `origin`, never by living somewhere else. `materialize.nix` builds
  `declaredEdges ++ ruleEdges ++ promotedEdges` and groups by tuple key before any projection.
  Keep all site, proof and promotion occurrences. Facts annotate admitted keys only. Use the SQL
  booleans `hasRule` and `hasDeclaration` independently. The scalar projection is retired.
- **It re-exports nothing of its substrate.** gen-select, gen-graph, gen-prelude and gen-program arrive as
  injected VALUES; no construct of theirs is republished under a name here.
- **It realizes one provenance semiring, in one place.** `i.query`'s `witness` is minimal
  why-provenance, Irr(K_Why), over SPJRU plus `reaches` (Cheney, Chiticariu & Tan 2009 §5, Prop 5.7;
  Green, Karvounarakis & Tannen 2007); the `reaches` annotations come from gen-scope's `whyModel`,
  called through the injected `scope`, never re-exported. `origins` and `why` stay
  why/derivation records about a run, and nothing computes with them algebraically.
- **It imports the SQL parser from nowhere.** `gen-scope/examples/` is not published surface, and a
  second root input to reach one is what ADR-0037 forbids, so the parser and executor are COPIES
  under an origin header.

<!-- gen-citations:end -->
