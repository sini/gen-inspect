# CELL 6 — THE DOORS. SIX SHAPES, ALL LOUD, EVERY REFUSAL ASSERTED BY ITS MESSAGE.
#
# ★★ WHY THESE ARE THE COMPONENT AND NOT A NICETY. Against a raw row source EVERY one of these
# shapes reads `[]` or a row of `null`s AT EXIT 0 — an unknown table yields no rows, a typo'd column
# projects `null`, a label value nothing publishes yields the empty answer. All three are
# indistinguishable from "the rule produced nothing", which is the one reading this library exists
# to make impossible. A door that refuses is what turns an owner's wrong answer into a question.
#
# ★ WHY A SECOND OUTPUT RATHER THAN A SECOND SUITE. The batch asserter behind `checks.default`
# evaluates every cell's `expr` UNCONDITIONALLY and quantifies over `config.flake.tests`, so a cell
# with a throwing `expr` CRASHES that gate rather than failing it. Hosting these on
# `flake.testsError` puts them outside that quantifier while keeping them live on the nix-unit path,
# and being outside `./tests` is what keeps the split structural rather than conventional.
#
#   nix-unit --flake ./ci#tests        # the suites
#   nix-unit --flake ./ci#testsError   # these cells
#
# ★★ `expectedError.msg` IS SEARCHED, NOT WHOLE-MATCHED, so a pattern naming a PREFIX of the message
# passes against a message that says something else after it — which would make these cells agree
# with the very rewording they exist to catch. Every pattern below is anchored at both ends and
# built by ESCAPING THE LITERAL TEXT rather than by hand.
{
  genInspect,
  genProgram,
  genScope,
  genPrelude,
  admitted,
  withdrawn,
  ...
}:
let
  exactly = msg: "^" + genPrelude.escapeRegex msg + "$";
  contains = msg: genPrelude.escapeRegex msg;
  # gen-prelude's refusal text, composed with this library's own literal door, field and accepted
  # set: every assertion kept, none of gen-prelude's wording copied.
  inherit (genPrelude) refusals;

  q = admitted.inspector.query;

  # ── WHY-NOT (the controls are in `./tests/whynot.nix`) ──
  whyNotA = admitted.inspector.whyNot;
  ringsKey = builtins.toJSON [
    "rings"
    "hemony"
    "bourdon"
  ];
  reachesAtom =
    s: d:
    builtins.toJSON [
      "reaches"
      "*"
      s
      d
    ];
  overlapDeclarations = [
    {
      head = "stop";
      relata = [ ];
    }
    {
      head = "reach:a:b";
      neg = [ "stop" ];
      relata = [
        "a"
        "b"
      ];
      label = "reach";
    }
  ];
  # The landing gate's overlap subject, declared too: the declined edge holds (controls in
  # `./tests/whynot.nix`).
  overlapInspector = genInspect.mkInspector {
    register.v = {
      a = { };
      b = { };
    };
    relations.reach.a = [ "b" ];
    declarations = overlapDeclarations;
    model = genProgram.model {
      program = genProgram.program [
        "a"
        "b"
      ] overlapDeclarations;
      interpretation = [ ];
      prior = null;
      complete = true;
    };
    minted = emptyMint;
  };
  overlapKey = builtins.toJSON [
    "reach"
    "a"
    "b"
  ];
  adjudicationRefusal = "gen-inspect: the table 'adjudication' is refused by the witness-bearing query (`i.query`): its row is the stable-model criterion's statement about the whole program, which no node or edge key derives, so it has no why-provenance. Use `i.show` for the display without witnesses";
  withdrawnRefusal = "gen-inspect: the table 'withdrawn' is refused by the witness-bearing query (`i.query`): a withdrawn row exists because no derivation of its edge fired, which is non-monotone, so it has no why-provenance. Use `i.show` for the display without witnesses";
  ownTableSubject = kind: {
    register.${kind}.a = { };
    relations = { };
    declarations = [ ];
    model.verdict = _: "false";
    minted = emptyMint;
  };
  ownTableRefusal =
    kind:
    "gen-inspect: register kind(s) '${kind}' share a name with a table the IR itself publishes (edge, withdrawn, adjudication, reaches); a kind is a table name, so the IR's table would silently replace it; rename the kind";

  # `reaches` is known without being an IR table: the program route computes it.
  knownTables = "adjudication, belfry, chime, edge, peal, reaches, ringer, tocsin, withdrawn";

  # ── THE FIXTURE FOR THE IR DOOR ──
  # A reached edge that no rule derives and no relation declares: a labelled FACT at the published
  # label `housed`. gen-program reaches it, and nothing gives it an IR key. This is the defect a
  # hand-written dynamic-label list creates, driven here WITHOUT touching `lib/materialize.nix`.
  strayDeclarations = [
    {
      head = "housed:bourdon:campanile";
      relata = [
        "bourdon"
        "campanile"
      ];
      label = "housed";
    }
  ];
  strayModel = genProgram.model {
    prior = null;
    program = genProgram.program [
      "bourdon"
      "campanile"
    ] strayDeclarations;
    complete = true;
    interpretation = [ ];
  };
  strayIr = genInspect.materializeIr {
    register.tocsin.bourdon = { };
    relations.housed.bourdon = [ ];
    declarations = strayDeclarations;
    model = strayModel;
    minted = emptyMint;
  };

  verdictModel = genProgram.model {
    program = genProgram.program [ ] [ ];
    interpretation = [ ];
    prior = null;
    complete = true;
  };
  growingIr = genInspect.materializeIr {
    register.v = {
      a = { };
      b = { };
    };
    relations = { };
    minted = emptyMint;
    declarations = [ (builtins.head cycleDeclarations) ];
    model = genProgram.model {
      program =
        genProgram.program
          [
            "a"
            "b"
          ]
          [ (builtins.head cycleDeclarations) ];
      interpretation = [ ];
      prior = null;
      complete = false;
    };
  };

  # ── THE FIXTURE FOR THE UNDEFINED HEAD ──
  # A negative cycle, `reach:a:b :- not held:a:b` and `held:a:b :- not reach:a:b`: the well-founded
  # model leaves `reach:a:b` UNDEFINED (ADR-0020). Its control, the same fixture without `held`, is in
  # `./tests/ir.nix`.
  cycleDeclarations = [
    {
      head = "reach:a:b";
      neg = [ "held:a:b" ];
      relata = [
        "a"
        "b"
      ];
      label = "reach";
    }
    {
      head = "held:a:b";
      neg = [ "reach:a:b" ];
      relata = [
        "a"
        "b"
      ];
    }
  ];
  cycleIr = genInspect.materializeIr {
    register.v = {
      a = { };
      b = { };
    };
    relations = { };
    minted = emptyMint;
    declarations = cycleDeclarations;
    model = genProgram.model {
      program = genProgram.program [
        "a"
        "b"
      ] cycleDeclarations;
      interpretation = [ ];
      prior = null;
      complete = true;
    };
  };

  # ── THE FIXTURE FOR THE PROMOTED HEAD ──
  # A bodied labelled edge and a promoted head under one guard (gen-program's `promote`):
  # both included. The promoted head is a node only the caller's mint can give an identity, so the
  # subject carries the mint's output as `minted`, and every mint that is not exactly the included
  # promoted heads, well-formed, is refused by name. The live control of every mint door is the
  # caller's real mint, which materializes the node and its two rule-origin edges.
  promotingDeclarations =
    promoted:
    [
      {
        head = "go";
        relata = [ ];
      }
      {
        head = "reach:a:b";
        pos = [ "go" ];
        relata = [
          "a"
          "b"
        ];
        label = "reach";
      }
    ]
    ++ (
      if promoted then
        [
          {
            head = "seam:a:b";
            pos = [ "go" ];
            relata = {
              left = "a";
              right = "b";
            };
            promote = "seam";
          }
        ]
      else
        [ ]
    );
  # The caller's mint for `seam:a:b`: the relata's emitters at pass 0 and the promoted record at
  # pass 1, in one closed run (ADR-0016 rulings 5, 7).
  promotingMinted =
    let
      m = promotingModel true;
      p = genProgram.ruleEdges m (promotingDeclarations true);
      entity = i: {
        pass = 0;
        identifier = i;
        kind = "v";
        relata = { };
        content = { };
        site = "t:${i}";
      };
      all = genScope.mintStrata { } (
        [
          (entity "a")
          (entity "b")
        ]
        ++ map (r: r // { pass = 1; }) p.promoted
      );
    in
    {
      nodes = { inherit (all.nodes) "seam:a:b"; };
      edges = builtins.filter (e: e.from == "seam:a:b") all.edges;
    };
  promotingModel =
    promoted:
    genProgram.model {
      program = genProgram.program [
        "a"
        "b"
      ] (promotingDeclarations promoted);
      interpretation = [ ];
      prior = null;
      complete = true;
    };
  emptyMint = {
    nodes = { };
    edges = [ ];
  };
  # ── THE FIXTURE FOR A USER COLUMN NAMED `witness` ──
  # Two nodes whose attribute `witness` holds two distinct values. Its live controls (the same shape
  # without the attribute serves through `i.query`, and `i.show` serves the values) are in
  # `./tests/provenance.nix`.
  witnessAttrInspector = genInspect.mkInspector {
    register.bell = {
      tenor.witness = "alpha";
      treble.witness = "beta";
    };
    relations = { };
    declarations = [ ];
    model.verdict = _: "false";
    minted = emptyMint;
  };
  # ── THE PLANTED WITNESS ──
  # `i.query`'s own route over a one-edge subject, every `reaches` annotation planted to throw. The
  # cell below is the plant's live control; its unforced arm is in `./tests/provenance.nix`.
  plantedRows =
    let
      facts = genInspect.materializeIr {
        register.vertex = {
          a = { };
          b = { };
        };
        relations.e.a = [ "b" ];
        declarations = [ ];
        model.verdict = _: "false";
        minted = emptyMint;
      };
      routed = genInspect.compile (genInspect.checkQuery (genInspect.parseSql "SELECT src, dst FROM reaches WHERE via = '*'") facts) facts;
    in
    genInspect.evalWitnessed (builtins.mapAttrs (
      _: builtins.mapAttrs (_: _: throw "gen-inspect: the witness was forced")
    ) routed.annotations) routed.ast routed.tables;
  witnessColumnRefusal = "gen-inspect: a projected column named 'witness' is refused by the witness-bearing query (`i.query`): a row carries its provenance under `witness`, which would replace the column's value. Use `i.show` for the display without witnesses";
  # ── THE FIXTURE FOR A NODE'S OWN `name` OR `kind` ──
  # `tenor` carries the given copy and `treble` none, beside a `clapper` table whose nodes carry
  # neither. ONE collision per fixture: which of two colliding cells is forced first is the
  # evaluator's order (an attrset's members, a sort's comparisons), so two would make the message a
  # function of the evaluator. The unplanted arms (an equal string serves, the gen-schema shape and
  # C25 among them; a column or row the query does not read is not forced) are in
  # `./tests/provenance.nix`.
  collidingInspector =
    own:
    genInspect.mkInspector {
      register = {
        bell = {
          tenor = own // {
            weight = 1;
          };
          treble.weight = 2;
        };
        clapper = {
          c1.weight = 1;
          c2.weight = 2;
        };
      };
      relations = { };
      declarations = [ ];
      model.verdict = _: "false";
      minted = emptyMint;
    };
  ownName = collidingInspector { name = "alpha"; };
  ownKind = collidingInspector { kind = "heavy"; };
  collisionRefusal =
    col: id: kind: shown: canonical:
    "gen-inspect: column '${col}' of node '${id}' (kind '${kind}') is refused: the node carries its own '${col}', ${shown}, which is not its canonical ${col} \"${canonical}\"; rename the attribute (`i.facts.nodes` keeps its value)";
  tenorName = collisionRefusal "name" "tenor" "bell" "\"alpha\"" "tenor";
  tenorKind = collisionRefusal "kind" "tenor" "bell" "\"heavy\"" "bell";
  # One node per value: a copy that is not a string is a collision even where it would print as the
  # canonical value.
  ownValue =
    col: v:
    (genInspect.mkInspector {
      register.bell.tenor = {
        ${col} = v;
        weight = 1;
      };
      relations = { };
      declarations = [ ];
      model.verdict = _: "false";
      minted = emptyMint;
    }).show
      "SELECT ${col} FROM bell";
  promotingIrOf =
    {
      promoted ? true,
      register ? {
        v = {
          a = { };
          b = { };
        };
      },
      minted,
    }:
    genInspect.materializeIr {
      inherit register minted;
      relations = { };
      declarations = promotingDeclarations promoted;
      model = promotingModel promoted;
    };
  withNode = n: promotingMinted // { nodes."seam:a:b" = n; };
  realNode = promotingMinted.nodes."seam:a:b";
  # Under `tryEval`, so a refuse-everything `materializeIr` reds every mint door with `assertion failed`
  # instead of matching its pinned message.
  mintControl =
    let
      good = promotingIrOf { minted = promotingMinted; };
      control = builtins.tryEval (
        builtins.deepSeq good.edges {
          node = builtins.filter (n: n.id == "seam:a:b") good.nodes;
          edges = map (
            e: "${e.label}:${e.src}:${e.dst}:${if e.origin.promotions != [ ] then "rule" else "missing"}"
          ) (builtins.filter (e: e.src == "seam:a:b") good.edges);
        }
      );
    in
    control.success
    &&
      control.value == {
        node = [
          {
            id = "seam:a:b";
            kind = "seam";
            attrs = {
              inherit (realNode) identity;
              content = { };
            };
          }
        ];
        edges = [
          "left:seam:a:b:a:rule"
          "right:seam:a:b:b:rule"
        ];
      };
  refusedUnderControl =
    bad:
    assert mintControl;
    builtins.deepSeq bad.edges bad;
  mintRefusal =
    fault:
    exactly "gen-inspect: the subject's `minted` does not match the model's promoted heads: ${fault}";

  # ── THE FIXTURE FOR THE MODEL'S FORM ──
  # `./tests/ir.nix`'s `uncontested` subject with gen-scope's `solve` record in place of gen-program's
  # result record. The subject's `model` is gen-program's record: it is what binds the verdicts to
  # the declarations they were solved from, and a bare solve record carries no such binding.
  solveRecordDeclarations = [
    {
      head = "reach:a:b";
      neg = [ "held:a:b" ];
      relata = [
        "a"
        "b"
      ];
      label = "reach";
    }
  ];
  solveRecordIr = genInspect.materializeIr {
    register.v = {
      a = { };
      b = { };
    };
    relations = { };
    minted = emptyMint;
    declarations = solveRecordDeclarations;
    model = genScope.solve [ ] (
      genProgram.program [
        "a"
        "b"
      ] solveRecordDeclarations
    );
  };
  # ── THE VIEW OPTIONS' FIXTURE ──
  renderOptions = [
    "direction"
    "shapeOf"
    "labelOf"
    "nest"
  ];
  parentEdge = src: dst: {
    inherit src dst;
    label = "parent";
    origin = {
      declarations = [ { site = "fixture"; } ];
      facts = [ ];
      derivations = [ ];
      promotions = [ ];
    };
  };
  renderIr = {
    nodes =
      map
        (id: {
          inherit id;
          kind = "k";
        })
        [
          "a"
          "b"
          "c"
        ];
    edges = [ (parentEdge "a" "b") ];
  };

in
{
  # An unknown root argument is refused by name before `forced` resolves anything, so the throwing
  # `src` is never reached.
  flake.testsError.root-entry.test-an-unknown-root-argument-is-refused-by-name-before-any-dependency = {
    expr = builtins.deepSeq (import ../default.nix {
      prelude = genPrelude;
      src = _: throw "tests-error rootPlanted: a dependency was resolved before the check";
      bogus = 1;
    }) true;
    expectedError.msg =
      "^"
      + genPrelude.escapeRegex (
        genPrelude.refusals.unknownOption "gen-inspect" (builtins.attrNames (
          builtins.functionArgs (import ../default.nix)
        )) "bogus"
      )
      + "$";
  };

  flake.testsError = {
    # ── THE WITNESS-BEARING ENTRY REFUSES WHAT IS OUTSIDE SPJRU, AND NAMES `i.show` ──
    # The live controls are `./tests/provenance.nix`'s `show` cells and its inner-join cell.
    test-query-refuses-a-left-join-by-name = {
      expr = q "SELECT t.name FROM tocsin t LEFT JOIN chime c ON c.name = t.name";
      expectedError.msg = exactly "gen-inspect: LEFT JOIN is refused by the witness-bearing query (`i.query`): a padded row exists because a match is absent, which is non-monotone, so it has no why-provenance. Use `i.show` for the display without witnesses";
    };
    test-query-refuses-an-order-by-by-name = {
      expr = q "SELECT name FROM tocsin ORDER BY name";
      expectedError.msg = exactly "gen-inspect: ORDER BY is refused by the witness-bearing query (`i.query`): an order is outside SPJRU, whose answer is a set. Use `i.show` for the display without witnesses";
    };
    test-query-refuses-a-limit-by-name = {
      expr = q "SELECT name FROM tocsin LIMIT 1";
      expectedError.msg = exactly "gen-inspect: LIMIT is refused by the witness-bearing query (`i.query`): a limit is outside SPJRU, whose answer is a set. Use `i.show` for the display without witnesses";
    };
    test-a-forced-planted-witness-throws-by-its-message = {
      expr = builtins.deepSeq (map (r: r.witness) plantedRows) null;
      expectedError.msg = exactly "gen-inspect: the witness was forced";
    };
    # ── A USER COLUMN NAMED `witness` IS REFUSED BY NAME, EXPLICIT OR THROUGH `*` ──
    test-query-refuses-a-projected-witness-column-by-name = {
      expr = witnessAttrInspector.query "SELECT name, witness FROM bell";
      expectedError.msg = exactly witnessColumnRefusal;
    };
    test-query-refuses-a-star-reaching-a-witness-column-by-name = {
      expr = witnessAttrInspector.query "SELECT * FROM bell";
      expectedError.msg = exactly witnessColumnRefusal;
    };
    # ── A NODE'S OWN `name` OR `kind` THAT IS NOT ITS CANONICAL STRING IS REFUSED WHERE READ ──
    # On both entries, in every clause that reads the column, and through `*` and `t.*`.
    test-query-refuses-an-unequal-own-name-by-name = {
      expr = ownName.query "SELECT name FROM bell";
      expectedError.msg = exactly tenorName;
    };
    test-show-refuses-an-unequal-own-name-by-name = {
      expr = ownName.show "SELECT name FROM bell";
      expectedError.msg = exactly tenorName;
    };
    test-query-refuses-an-unequal-own-kind-by-name = {
      expr = ownKind.query "SELECT kind FROM bell";
      expectedError.msg = exactly tenorKind;
    };
    test-show-refuses-an-unequal-own-kind-by-name = {
      expr = ownKind.show "SELECT kind FROM bell";
      expectedError.msg = exactly tenorKind;
    };
    test-query-refuses-a-star-reading-an-unequal-own-kind-by-name = {
      expr = ownKind.query "SELECT * FROM bell";
      expectedError.msg = exactly tenorKind;
    };
    test-show-refuses-a-star-reading-an-unequal-own-kind-by-name = {
      expr = ownKind.show "SELECT * FROM bell";
      expectedError.msg = exactly tenorKind;
    };
    test-query-refuses-an-unequal-own-name-read-by-where = {
      expr = ownName.query "SELECT weight FROM bell WHERE name = 'alpha'";
      expectedError.msg = exactly tenorName;
    };
    test-show-refuses-an-unequal-own-name-read-by-where = {
      expr = ownName.show "SELECT weight FROM bell WHERE name = 'alpha'";
      expectedError.msg = exactly tenorName;
    };
    test-show-refuses-an-unequal-own-name-read-by-order-by = {
      expr = ownName.show "SELECT weight FROM bell ORDER BY name";
      expectedError.msg = exactly tenorName;
    };
    test-query-refuses-an-unequal-own-name-read-by-on = {
      expr = ownName.query "SELECT c.weight FROM clapper c JOIN bell b ON b.name = c.weight";
      expectedError.msg = exactly tenorName;
    };
    test-show-refuses-a-qualified-star-reading-an-unequal-own-kind = {
      expr = ownKind.show "SELECT b.* FROM clapper c JOIN bell b ON b.weight = c.weight";
      expectedError.msg = exactly tenorKind;
    };
    # The small table: a copy that is not a string is a collision, whatever it would print as.
    test-an-own-name-that-is-an-int-is-refused = {
      expr = ownValue "name" 1;
      expectedError.msg = exactly (collisionRefusal "name" "tenor" "bell" "a int" "tenor");
    };
    test-an-own-name-that-is-null-is-refused = {
      expr = ownValue "name" null;
      expectedError.msg = exactly (collisionRefusal "name" "tenor" "bell" "a null" "tenor");
    };
    test-an-own-name-that-is-a-list-of-the-id-is-refused = {
      expr = ownValue "name" [ "tenor" ];
      expectedError.msg = exactly (collisionRefusal "name" "tenor" "bell" "a list" "tenor");
    };
    test-an-own-kind-that-is-a-bool-is-refused = {
      expr = ownValue "kind" true;
      expectedError.msg = exactly (collisionRefusal "kind" "tenor" "bell" "a bool" "bell");
    };
    test-an-own-kind-that-is-an-unequal-string-is-refused = {
      expr = ownValue "kind" "Bell";
      expectedError.msg = exactly (collisionRefusal "kind" "tenor" "bell" "\"Bell\"" "bell");
    };
    # A copy that throws raises its OWN error when the column is read: not swallowed, not replaced.
    test-an-own-name-that-throws-raises-its-own-error = {
      expr = ownValue "name" (throw "gen-inspect-test: the copy itself throws");
      expectedError.msg = exactly "gen-inspect-test: the copy itself throws";
    };
    # ── ONE ID UNDER TWO KINDS IS REFUSED BY NAME, WITH THE KINDS ──
    # The live control is `./tests/provenance.nix`'s `test-disjoint-kinds-materialize`.
    test-an-id-under-two-kinds-is-refused-by-name = {
      expr =
        (genInspect.materializeIr {
          register = {
            k1.x = { };
            k2.x = { };
          };
          relations = { };
          declarations = [ ];
          model.verdict = _: "false";
          minted = {
            nodes = { };
            edges = [ ];
          };
        }).nodes;
      expectedError.msg = exactly "gen-inspect: node id(s) registered under more than one kind: 'x' is of kind(s) k1, k2; a node is keyed by its id, so the kinds must not share one";
    };

    # ── DOOR 11: A gen-scope SOLVE RECORD AS THE MODEL IS REFUSED BY NAME ──
    # Its control is `./tests/ir.nix`'s `test-an-uncontested-head-is-true-and-its-edge-is-a-rule-edge`.
    # The pinned text is GEN-PROGRAM's whole message, `(in prelude.checkRequired)` included, so a
    # gen-program reword reds this cell at the next relock, as Door 10 does.
    test-a-gen-scope-solve-record-as-the-model-is-refused-by-name = {
      expr = builtins.deepSeq solveRecordIr.edges solveRecordIr;
      expectedError.msg = exactly (
        refusals.missingField "gen-program.ruleEdges: the `model` operand (a gen-program result record)" [
          "complete"
          "resolve"
          "rules"
        ] "complete"
      );
    };

    # ── DOOR 1: an unknown table, refused by name WITH THE KNOWN SET ──
    test-an-unknown-table-is-refused-by-name-with-the-known-set = {
      expr = q "SELECT name FROM anvils";
      expectedError.msg = exactly "gen-inspect: unknown name 'anvils'; known: ${knownTables}";
    };

    # A PLURAL of a real table. The copied executor's origin carried a 23-entry alias table that made
    # this work by accident; `lib/executor.nix` strips it to the identity under ADR-0035, so the
    # plural is now an unknown name and says so.
    test-a-plural-of-a-real-table-is-refused = {
      expr = q "SELECT name FROM tocsins";
      expectedError.msg = exactly "gen-inspect: unknown name 'tocsins'; known: ${knownTables}";
    };

    # ── DOOR 2: an unknown column, refused against that table's own projection ──
    test-a-typo-in-a-column-is-refused-with-the-columns-that-exist = {
      expr = q "SELECT name FROM tocsin WHERE wieght = 'heavy'";
      expectedError.msg = exactly "gen-inspect: unknown name 'wieght'; known: belfry, kind, name, weight";
    };

    test-scalar-edge-origin-is-retired = {
      expr = q "SELECT origin FROM edge";
      expectedError.msg = exactly "gen-inspect: unknown name 'origin'; known: dst, hasDeclaration, hasRule, label, src, why";
    };

    test-an-unknown-projected-column-is-refused = {
      expr = q "SELECT belfrey FROM tocsin";
      expectedError.msg = exactly "gen-inspect: unknown name 'belfrey'; known: belfry, kind, name, weight";
    };

    # ── DOOR 3: the parser, with position ──
    test-a-reserved-word-at-column-position-is-a-parse-error = {
      expr = q "SELECT from, to FROM edge";
      expectedError.msg = contains "sql-parser: expected column reference, got keyword";
    };

    # ── DOOR 4: ★ AN UNKNOWN LABEL VALUE ──
    # `WHERE label = 'anvils'` is a WELL-FORMED query over a KNOWN column. Without this door it
    # returns `[]` at exit 0 and reads as "the rule produced nothing" — the same hazard class the
    # dynamic-edge cell closes for the graph answer. The label set is in hand; refusing costs
    # nothing.
    test-an-unknown-label-value-is-refused-off-the-label-set = {
      expr = q "SELECT src FROM edge WHERE label = 'anvils'";
      expectedError.msg = exactly "gen-inspect: unknown label 'anvils'; known: absorbs, admits, enrolled, housed, hung, rings";
    };

    # The same door on `kind`, which the IR contract names for exactly this: `kinds` is "what a
    # `WHERE kind = '…'` resolves against".
    test-an-unknown-kind-value-is-refused-off-the-kind-set = {
      expr = q "SELECT name FROM tocsin WHERE kind = 'anvil'";
      expectedError.msg = exactly "gen-inspect: unknown kind 'anvil'; known: belfry, chime, peal, ringer, tocsin";
    };

    # ── DOOR 5: ★ PATH ENUMERATION, refused at compile BY NAME, PERMANENTLY ──
    # On a cyclic graph the set of paths is infinite, so no gate serves it; the message says so and
    # names what to ask instead. (`reaches` and `why` were refused here until the program route
    # landed; they answer now, in `./tests/program.nix`.)
    test-path-enumeration-is-refused-as-permanent = {
      expr = q "SELECT dst FROM paths WHERE src = 'hemony'";
      expectedError.msg = exactly "gen-inspect: unsupported construct 'paths' (path enumeration); a cyclic graph has infinitely many paths, so no finite answer exists and no gate adds one. Ask `reaches` for what a path reaches and `why` for the edge that carries it.";
    };

    # `reachable` and `closure` are not aliases: one relation has one name, and the known set names it.
    test-a-synonym-of-reaches-is-an-unknown-name = {
      expr = q "SELECT dst FROM reachable";
      expectedError.msg = exactly "gen-inspect: unknown name 'reachable'; known: ${knownTables}";
    };

    # ── DOOR 9: ★ THE PROGRAM ROUTE'S VALUES ──
    # Without the `via` door an unknown label grounds no edge and answers the reflexive row alone at
    # exit 0 — "hemony reaches nothing".
    test-an-unknown-via-is-refused-off-the-label-set = {
      expr = q "SELECT dst FROM reaches WHERE src = 'hemony' AND via = 'anvils'";
      expectedError.msg = exactly "gen-inspect: unknown via 'anvils'; known: absorbs, admits, enrolled, housed, hung, rings, *";
    };

    # The door refuses an unknown source before gen-program's frozen-set door would.
    test-an-unknown-reaches-source-is-refused-off-the-relata-domain = {
      expr = q "SELECT dst FROM reaches WHERE src = 'anvil' AND via = '*'";
      expectedError.msg = exactly "gen-inspect: unknown src 'anvil'; known: campanile, lantern, compline, evensong, matins, chiming, full-circle, hemony, mears, rudhall, angelus, bourdon, sanctus, tenor";
    };

    # `why` on something that is neither an IR key nor a reaches atom.
    test-why-refuses-an-atom-it-cannot-derive = {
      expr = admitted.inspector.why "rings:hemony";
      expectedError.msg = exactly "gen-inspect: 'rings:hemony' is neither an IR edge key nor a reaches atom";
    };

    # A colon-joined atom is the retired spelling: it cannot say where one id ends, so it is refused
    # rather than split.
    test-why-refuses-a-colon-string-reaches-atom = {
      expr = admitted.inspector.why "reaches:*:hemony:bourdon";
      expectedError.msg = exactly "gen-inspect: 'reaches:*:hemony:bourdon' is neither an IR edge key nor a reaches atom";
    };

    # ── DOOR 6: ★ A REACHED EDGE WITH NO IR EDGE ──
    # THE DOOR THAT MAKES THE DERIVED LABEL SET SELF-CHECKING. Driven from a subject rather than by
    # editing the library: an edge gen-program reaches at a PUBLISHED label that nothing gives an IR
    # key. Without this the build reads its full edge count at exit 0 and answers a question about
    # that label with a true edge missing and nothing said.
    test-a-reached-edge-with-no-ir-edge-is-refused-by-name = {
      expr = builtins.deepSeq strayIr.origins strayIr;
      expectedError.msg = exactly "gen-inspect: reached edge(s) with neither a firing rule nor a declared relation: [\"housed\",\"bourdon\",\"campanile\"]";
    };

    # The interpretation supplies the head, but its sole rule needs an absent premise.
    test-carried-true-with-no-evidence-is-refused-by-name =
      let
        head = "l:a:b";
        nodes = [
          "a"
          "b"
        ];
        declarations = [
          {
            inherit head;
            label = "l";
            relata = nodes;
            pos = [ "go" ];
          }
        ];
        model = genProgram.model {
          prior = null;
          program = genProgram.program nodes declarations;
          complete = true;
          interpretation = [
            {
              atom = head;
              verdict = "true";
            }
          ];
        };
        origins =
          relations:
          (genInspect.materializeIr {
            register.v = {
              a = { };
              b = { };
            };
            inherit declarations model relations;
            minted = emptyMint;
          }).origins;
        key = builtins.toJSON [
          "l"
          "a"
          "b"
        ];
      in
      {
        expr =
          assert
            (genProgram.ruleEdges model declarations).reached == [
              {
                from = "a";
                to = "b";
                label = "l";
              }
            ];
          assert
            (origins { l.a = [ "b" ]; }).${key} == {
              declarations = [ { site = "relations.l.a"; } ];
              facts = [ ];
              derivations = [ ];
              promotions = [ ];
            };
          builtins.deepSeq (origins { }) true;
        expectedError = {
          type = "ThrownError";
          msg = exactly "gen-inspect: reached edge(s) with neither a firing rule nor a declared relation: ${key}";
        };
      };

    # ── DOOR 10: ★ AN UNDEFINED HEAD IS REFUSED BY NAME, NOT DROPPED ──
    # Read off `trueAtoms`, this fixture's IR had no edge and forced at exit 0: an undefined atom is
    # in no list of true atoms. gen-program's `reached` refuses it, naming the head.
    test-an-undefined-head-is-refused-by-name = {
      expr = builtins.deepSeq cycleIr.edges cycleIr;
      expectedError.msg =
        "^" + genPrelude.escapeRegex "gen-program.ruleEdges: 'reach:a:b' is UNDEFINED (U)";
    };

    # ── DOOR 12: ★ AN INCLUDED PROMOTED HEAD WITH NO MINTED NODE IS REFUSED, NOT DROPPED ──
    # Each mint door's live control is `mintControl`, the caller's real mint, under `tryEval`.
    test-an-included-promoted-head-with-no-minted-node-is-refused-by-name = {
      expr = refusedUnderControl (promotingIrOf {
        minted = emptyMint;
      });
      expectedError.msg = mintRefusal "'seam:a:b' is an included promoted head with no minted node";
    };

    # ── DOOR 13: A MINTED NODE WITHOUT A NON-EMPTY STRING IDENTITY ──
    test-a-minted-node-with-no-identity-is-refused-by-name = {
      expr = refusedUnderControl (promotingIrOf {
        minted = withNode (removeAttrs realNode [ "identity" ]);
      });
      expectedError.msg = mintRefusal "minted node 'seam:a:b' carries no identity";
    };

    # A present `identity` is not an identity: `null` was admitted at exit 0 by a presence test.
    test-a-minted-node-with-a-null-identity-is-refused-by-name = {
      expr = refusedUnderControl (promotingIrOf {
        minted = withNode (realNode // { identity = null; });
      });
      expectedError.msg = mintRefusal "minted node 'seam:a:b' carries no identity";
    };

    # ── DOOR 14: A MINTED NODE OF ANOTHER KIND ──
    # Without it the IR drew `seam/hem:0`: the record's kind beside another kind's identity.
    test-a-minted-node-of-another-kind-is-refused-by-name = {
      expr = refusedUnderControl (promotingIrOf {
        minted = withNode (
          realNode
          // {
            kind = "hem";
            identity = "hem:0";
          }
        );
      });
      expectedError.msg = mintRefusal "minted node 'seam:a:b' is of kind 'hem', not its promotion's kind 'seam'";
    };

    # ── DOOR 15: A MINTED HEAD THAT IS ALREADY A REGISTERED NODE ──
    # Under its own kind the register's attrs were overwritten; under another kind the IR held two
    # nodes of one id. Both at exit 0.
    test-a-minted-head-already-registered-is-refused-by-name = {
      expr = refusedUnderControl (promotingIrOf {
        register = {
          v = {
            a = { };
            b = { };
            "seam:a:b" = { };
          };
          seam."seam:a:b".stale = true;
        };
        minted = promotingMinted;
      });
      expectedError.msg = mintRefusal "minted node 'seam:a:b' is already a registered node, of kind(s) seam, v";
    };

    # ── DOOR 16: A MINTED EDGE FROM NO MINTED NODE ──
    # Drawn per minted node, such an edge was in no node's set and was silently absent from the IR.
    test-a-minted-edge-from-no-minted-node-is-refused-by-name = {
      expr = refusedUnderControl (promotingIrOf {
        minted = promotingMinted // {
          edges = promotingMinted.edges ++ [
            {
              from = "seam:ghost";
              to = "a";
              label = "left";
            }
          ];
        };
      });
      expectedError.msg = mintRefusal "minted edge '${
        builtins.toJSON [
          "left"
          "seam:ghost"
          "a"
        ]
      }' is from 'seam:ghost', which is no minted node";
    };

    # ── DOOR 17: A MINT CARRIED BY A SUBJECT THAT PROMOTES NOTHING ──
    # `minted` is required, so the door always runs; read only when a declaration was promoted, this
    # mint was ignored at exit 0.
    test-a-mint-on-a-subject-that-promotes-nothing-is-refused-by-name = {
      expr = refusedUnderControl (promotingIrOf {
        promoted = false;
        minted = promotingMinted;
      });
      expectedError.msg = mintRefusal "minted node 'seam:a:b' is not a promoted head this model includes";
    };

    # ── DOOR 8: ★ A QUALIFIER NO FROM/JOIN ITEM DECLARES ──
    # The executor resolves a qualifier it does not know to the UNQUALIFIED row, so without this door
    # `x.name` below projected the JOINED table's `name` at exit 0 — a wrong answer, not an empty one.
    # The known set is each item's correlation name: its alias, else its table name.
    test-an-unknown-qualifier-is-refused-with-the-declared-qualifiers = {
      expr = q "SELECT x.name FROM tocsin t JOIN belfry b ON t.belfry = b.name";
      expectedError.msg = exactly "gen-inspect: unknown qualifier 'x'; known: t, b";
    };

    # An ALIASED table's own name is not a qualifier: the alias replaces it, as SQL's range-variable
    # rule says. Refused rather than resolved, so `tocsin` cannot mean two rows in a self-join.
    test-an-aliased-tables-own-name-is-not-a-qualifier = {
      expr = q "SELECT tocsin.name FROM tocsin t JOIN belfry b ON t.belfry = b.name";
      expectedError.msg = exactly "gen-inspect: unknown qualifier 'tocsin'; known: t, b";
    };

    # Two items with one correlation name make every reference to it ambiguous.
    test-a-duplicate-qualifier-is-refused-by-name = {
      expr = q "SELECT tocsin.name FROM tocsin JOIN tocsin ON tocsin.belfry = tocsin.name";
      expectedError.msg = exactly "gen-inspect: duplicate qualifier 'tocsin'; give each FROM/JOIN item a distinct alias";
    };

    # ── DOOR 18: ★ A JOIN THAT WOULD ANSWER WRONG AT EXIT 0 ──
    # A joined row is `left // right`, so a column both sides carry read the right side's value
    # (`name = 'angelus'` below matched nothing and answered `[ ]`), `SELECT *` returned the right
    # side's value for every shared column, and a projection of two columns of one name kept one.
    test-an-unqualified-column-two-joined-items-carry-is-refused-by-name = {
      expr = q "SELECT t.name FROM tocsin t JOIN belfry b ON t.belfry = b.name WHERE name = 'angelus'";
      expectedError.msg = exactly "gen-inspect: ambiguous column 'name'; carried by t, b; qualify it";
    };

    test-select-star-over-a-join-with-a-shared-column-is-refused-by-name = {
      expr = q "SELECT * FROM tocsin t JOIN belfry b ON t.belfry = b.name";
      expectedError.msg = exactly "gen-inspect: SELECT * over a join is ambiguous; kind, name are carried by more than one of t, b; name the columns";
    };

    test-two-output-columns-of-one-name-are-refused-by-name = {
      expr = q "SELECT t.name, b.name FROM tocsin t JOIN belfry b ON t.belfry = b.name";
      expectedError.msg = exactly "gen-inspect: duplicate output column 'name'; a projection keys by column name, so the second would replace the first";
    };

    test-a-star-inside-a-column-list-is-refused-by-name = {
      expr = q "SELECT t.*, b.name FROM tocsin t JOIN belfry b ON t.belfry = b.name";
      expectedError.msg = exactly "gen-inspect: 't.*' inside a column list is not a column; select it alone or name the columns";
    };

    # The text parser refuses `SELECT *, name` itself; the published `evalQuery` takes an AST, so the
    # executor's own refusal is driven with the star unqualified.
    test-an-unqualified-star-inside-a-column-list-is-refused-by-name = {
      expr =
        let
          ast = genInspect.parseSql "SELECT t.*, t.weight FROM tocsin t";
        in
        genInspect.evalQuery (
          ast // { select = map (c: c // { table = if c.column == "*" then null else c.table; }) ast.select; }
        ) admitted.inspector.facts.tables;
      expectedError.msg = exactly "gen-inspect: '*' inside a column list is not a column; select it alone or name the columns";
    };

    # `weight` is tocsin's alone, but tocsin joins after this ON.
    test-an-on-column-no-item-in-scope-carries-is-refused-by-name = {
      expr = q "SELECT b.name FROM belfry b JOIN chime c ON weight = c.name JOIN tocsin t ON t.belfry = b.name";
      expectedError.msg = exactly "gen-inspect: column 'weight' is not carried by an item in scope at its JOIN (b, c); qualify it or join its table first";
    };

    test-an-unqualified-order-by-column-two-items-carry-is-refused-by-name = {
      expr = q "SELECT t.name FROM tocsin t JOIN belfry b ON t.belfry = b.name ORDER BY name";
      expectedError.msg = exactly "gen-inspect: ambiguous column 'name'; carried by t, b; qualify it";
    };

    # The reaches-edge pair of program.nix's C-1: `src` is carried by both items.
    test-an-unqualified-src-over-reaches-and-edge-is-refused-by-name = {
      expr = q "SELECT r.src, r.dst FROM reaches r JOIN edge e ON r.dst = e.dst WHERE src = 'bourdon' AND via = '*'";
      expectedError.msg = exactly "gen-inspect: ambiguous column 'src'; carried by r, e; qualify it";
    };

    # A malformed `[`-led atom is refused by name; `fromJSON` on it would abort uncatchably.
    test-why-refuses-a-malformed-list-atom-by-name = {
      expr = admitted.inspector.why "[x";
      expectedError.msg = exactly "gen-inspect: '[x' is neither an IR edge key nor a reaches atom";
    };

    # ── DOOR 7: mkInspector refuses a non-scope, NAMING THE MISSING FIELDS ──
    # The gen-graph case goes through an explicit wrapper rather than a shape probe, so everything
    # that is neither reaches this refusal.
    test-a-non-scope-is-refused-naming-every-missing-field = {
      expr = genInspect.mkInspector { register = { }; };
      expectedError.msg = exactly "gen-inspect: not an evaluated scope; missing field(s): relations, declarations, model, minted";
    };

    test-a-partial-scope-names-only-what-is-missing = {
      expr = genInspect.mkInspector {
        register = { };
        relations = { };
        declarations = [ ];
      };
      expectedError.msg = exactly "gen-inspect: not an evaluated scope; missing field(s): model, minted";
    };

    # ── DOOR-CHECKS: `graphSubject`'s three named, catchable refusals, verbatim ──
    # `./tests/doors.nix` already proves each one is CATCHABLE at its own step's application; these
    # pin WHICH message fired and that it names the door first (R6), matching this file's own idiom.
    test-graphsubject-missing-required-field-names-the-door = {
      expr = builtins.deepSeq (genInspect.graphSubject { } { nodes = [ "a" ]; }) null;
      expectedError.msg = exactly (
        refusals.missingField "gen-inspect.graphSubject" [ "nodes" "perLabel" ] "perLabel"
      );
    };

    # Containment is a function, so the lift refuses a second `parent` target by name where the walk
    # reads it, rather than resolving over a graph the calculus cannot represent.
    test-a-node-with-two-parent-targets-is-refused-by-the-lift = {
      expr =
        let
          g = genInspect.fromGraph { } {
            nodes = [
              "a"
              "b"
              "c"
            ];
            perLabel.parent =
              id:
              if id == "a" then
                [
                  "b"
                  "c"
                ]
              else
                [ ];
          };
        in
        builtins.deepSeq (genScope.resolve {
          wf = genScope.wellFormed {
            alphabet = g.facts.labels;
            expression = "parent*";
          };
          dataFilter = _: true;
        } g.facts.graph "a") null;
      expectedError.msg = contains "gen-inspect: node 'a' has 2 'parent' targets";
    };

    test-graphsubject-unknown-option-names-the-door = {
      expr = builtins.seq (genInspect.graphSubject { zzgi9k3qx = 1; }) null;
      expectedError.msg = exactly (
        refusals.unknownOption "gen-inspect.graphSubject" [ "kind" ] "zzgi9k3qx"
      );
    };
    # G10: the option given on the graph record is refused by name, naming the options step.
    test-graphsubject-option-on-the-record-names-the-door = {
      expr = builtins.seq (genInspect.graphSubject { } {
        nodes = [ "a" ];
        perLabel = { };
        kind = "node";
      }) null;
      expectedError.msg = exactly (
        refusals.guardedField "gen-inspect.graphSubject" "gen-inspect.graphSubject" "kind"
      );
    };

    # ── THE VIEW OPTIONS: every refusal names the renderer the caller invoked (R6) ──
    test-a-renderer-refuses-an-unknown-option-by-name = {
      expr = builtins.seq (genInspect.render.mermaid { zzgi9k3qx = 1; }) null;
      expectedError.msg = exactly (
        refusals.unknownOption "gen-inspect.render.mermaid" renderOptions "zzgi9k3qx"
      );
    };
    # The as-built call shape, `render.dot ir`: the IR is read as an options set, and `edges` is no option.
    test-the-ir-first-call-shape-is-refused-by-name = {
      expr = builtins.seq (genInspect.render.dot renderIr) null;
      expectedError.msg = exactly (refusals.unknownOption "gen-inspect.render.dot" renderOptions "edges");
    };
    test-an-unknown-direction-is-refused-by-name = {
      expr = genInspect.render.mermaid { direction = "UP"; } renderIr;
      expectedError.msg = exactly "gen-inspect.render.mermaid: direction 'UP' is not a direction (accepted: BT, LR, RL, TB, TD)";
    };
    test-an-unknown-shape-is-refused-by-name = {
      expr = genInspect.render.dot { shapeOf = _: "blob"; } renderIr;
      expectedError.msg = exactly "gen-inspect.render.dot: shapeOf returned 'blob' for kind 'k', which is no shape (accepted: null, circle, cylinder, hexagon, rect, rhombus, round)";
    };
    test-a-non-string-label-is-refused-by-name = {
      expr = genInspect.render.mermaid { labelOf = _: 1; } renderIr;
      expectedError.msg = exactly "gen-inspect.render.mermaid: labelOf returned an int for node 'a', not a string";
    };
    test-a-non-function-label-of-is-refused-by-name = {
      expr = genInspect.render.dot { labelOf = "a"; } renderIr;
      expectedError.msg = exactly "gen-inspect.render.dot: labelOf must be a function from a node to a string, not 'a'";
    };
    test-a-non-function-shape-of-is-refused-by-name = {
      expr = genInspect.render.mermaid { shapeOf = { }; } renderIr;
      expectedError.msg = exactly "gen-inspect.render.mermaid: shapeOf must be a function from a kind to a shape or null, not a set";
    };
    test-a-non-bool-nest-is-refused-by-name = {
      expr = genInspect.render.dot { nest = "yes"; } renderIr;
      expectedError.msg = exactly "gen-inspect.render.dot: nest must be a bool, not 'yes'";
    };
    test-a-vertex-with-two-parents-is-refused-by-name = {
      expr = genInspect.render.mermaid { nest = true; } (
        renderIr
        // {
          edges = renderIr.edges ++ [ (parentEdge "a" "c") ];
        }
      );
      expectedError.msg = exactly "gen-inspect.render.mermaid: 'a' has 2 'parent' targets ([\"b\",\"c\"]); nesting draws containment, which is a function, so a vertex has at most one parent";
    };
    test-a-parent-cycle-is-refused-by-name = {
      expr = genInspect.render.dot { nest = true; } (
        renderIr
        // {
          edges = renderIr.edges ++ [
            (parentEdge "b" "c")
            (parentEdge "c" "a")
          ];
        }
      );
      expectedError.msg = exactly "gen-inspect.render.dot: the 'parent' edges form a cycle ([\"a\",\"b\",\"c\"]); nesting draws containment, which is a forest";
    };
    test-a-vertex-that-is-its-own-parent-is-refused-by-name = {
      expr = genInspect.render.mermaid { nest = true; } (
        renderIr
        // {
          edges = [ (parentEdge "a" "a") ];
        }
      );
      expectedError.msg = exactly "gen-inspect.render.mermaid: the 'parent' edges form a cycle ([\"a\"]); nesting draws containment, which is a forest";
    };
    # ── WHY-NOT: THE REFUSALS ──
    # W4: a mistyped dst grounds no rule, and without the dst door reads as "no rule derives it".
    test-whynot-refuses-an-unknown-dst-with-the-known-set = {
      expr = whyNotA (reachesAtom "campanile" "hemonyy");
      expectedError.msg = "^" + genPrelude.escapeRegex "gen-inspect: unknown dst 'hemonyy'; known: ";
    };
    # W5: an atom that holds is sent to `why`, never answered with zero rules.
    test-whynot-refuses-an-edge-of-the-ir-and-names-why = {
      expr = whyNotA ringsKey;
      expectedError.msg = exactly "gen-inspect: '${ringsKey}' is an edge of the IR, so it holds; ask `why` for its derivation";
    };
    test-whynot-refuses-a-reaches-atom-that-holds-and-names-why = {
      expr = whyNotA (reachesAtom "hemony" "bourdon");
      expectedError.msg = exactly "gen-inspect: '${reachesAtom "hemony" "bourdon"}' holds; ask `why` for its derivation";
    };
    test-whynot-refuses-a-non-atom-by-name = {
      expr = whyNotA "rings:hemony:bourdon";
      expectedError.msg = exactly "gen-inspect: 'rings:hemony:bourdon' is neither a withdrawn edge key nor a reaches atom";
    };
    # W6: `withdrawn` is refused by `i.query` in ANY position, on the non-monotone ground. An
    # existence-only cell would pass at a library with no such table (unknown name), so the message
    # is matched.
    test-query-refuses-withdrawn-in-from = {
      expr = withdrawn.inspector.query "SELECT src FROM withdrawn";
      expectedError.msg = exactly withdrawnRefusal;
    };
    test-query-refuses-withdrawn-in-a-join = {
      expr = withdrawn.inspector.query "SELECT w.dst FROM edge e JOIN withdrawn w ON e.src = w.src WHERE e.dst = 'chiming'";
      expectedError.msg = exactly withdrawnRefusal;
    };
    # The landing gate's C1: a declared edge a rule declines holds, so whyNot refuses it as an edge.
    test-whynot-refuses-a-declared-edge-a-rule-declines = {
      expr = overlapInspector.whyNot overlapKey;
      expectedError.msg = exactly "gen-inspect: '${overlapKey}' is an edge of the IR, so it holds; ask `why` for its derivation";
    };
    # P1 (ADR-0019's consumer clause): the false set is never ordered, counted or folded over.
    test-show-refuses-order-by-over-withdrawn = {
      expr = withdrawn.inspector.show "SELECT src FROM withdrawn ORDER BY dst";
      expectedError.msg = exactly "gen-inspect: ORDER BY over the table 'withdrawn' is refused: a withdrawn row explains an absence, and the false set is listed, never ordered, counted or folded over; list its rows without ORDER BY";
    };
    test-show-refuses-order-by-over-a-join-on-withdrawn = {
      expr = withdrawn.inspector.show "SELECT w.dst FROM edge e JOIN withdrawn w ON e.src = w.src ORDER BY w.dst";
      expectedError.msg = exactly "gen-inspect: ORDER BY over the table 'withdrawn' is refused: a withdrawn row explains an absence, and the false set is listed, never ordered, counted or folded over; list its rows without ORDER BY";
    };
    # LIMIT keeps the first rows of an implicit order: ordering over the false set. The control,
    # LIMIT served on `edge`, is in `./tests/whynot.nix`.
    test-show-refuses-limit-over-withdrawn = {
      expr = withdrawn.inspector.show "SELECT src FROM withdrawn LIMIT 1";
      expectedError.msg = exactly "gen-inspect: LIMIT over the table 'withdrawn' is refused: a limit keeps the first rows of an order, and the false set is listed, never ordered, counted or folded over; list its rows without LIMIT";
    };
    test-show-refuses-limit-over-a-join-on-withdrawn = {
      expr = withdrawn.inspector.show "SELECT w.dst FROM edge e JOIN withdrawn w ON e.src = w.src LIMIT 1";
      expectedError.msg = exactly "gen-inspect: LIMIT over the table 'withdrawn' is refused: a limit keeps the first rows of an order, and the false set is listed, never ordered, counted or folded over; list its rows without LIMIT";
    };
    # OFFSET is not in the grammar, so it is refused as text after the query, by name.
    test-show-refuses-offset-by-name = {
      expr = withdrawn.inspector.show "SELECT src FROM withdrawn OFFSET 1";
      expectedError.msg = exactly "sql-parser: unsupported text after the query, starting at 'OFFSET'; GROUP BY, HAVING and any clause after LIMIT are not part of this surface";
    };
    test-an-aggregate-is-refused-by-name = {
      expr = withdrawn.inspector.show "SELECT COUNT(src) FROM withdrawn";
      expectedError.msg = exactly "sql-parser: unsupported construct 'COUNT(…)': an aggregate or function folds the rows into a value, and a query here answers rows; list the rows instead";
    };
    test-a-group-by-is-refused-by-name-not-dropped = {
      expr = withdrawn.inspector.show "SELECT src FROM withdrawn GROUP BY src";
      expectedError.msg = exactly "sql-parser: unsupported text after the query, starting at 'GROUP'; GROUP BY, HAVING and any clause after LIMIT are not part of this surface";
    };
    # C3: a register kind named for one of the IR's own tables would be silently replaced by it.
    test-a-register-kind-named-edge-is-refused-by-name = {
      expr = genInspect.materializeIr (ownTableSubject "edge");
      expectedError.msg = exactly (ownTableRefusal "edge");
    };
    test-a-register-kind-named-withdrawn-is-refused-by-name = {
      expr = genInspect.materializeIr (ownTableSubject "withdrawn");
      expectedError.msg = exactly (ownTableRefusal "withdrawn");
    };
    test-a-register-kind-named-reaches-is-refused-by-name = {
      expr = genInspect.materializeIr (ownTableSubject "reaches");
      expectedError.msg = exactly (ownTableRefusal "reaches");
    };
    # A hand record without an integer `contested` is refused by name where `valuation` is read.
    test-an-adjudication-record-without-contested-is-refused-by-name = {
      expr =
        (genInspect.mkInspector {
          register.v.a = { };
          relations = { };
          declarations = [ ];
          model = {
            verdict = _: "false";
            adjudication.outcome = "admitted";
          };
          minted = emptyMint;
        }).show
          "SELECT valuation FROM adjudication";
      expectedError.msg = exactly "gen-inspect: the model's adjudication record carries no integer 'contested', so its valuation cannot be read; the record is gen-program's `adjudication`, whose every outcome states `contested`";
    };
    test-a-register-kind-named-adjudication-is-refused-by-name = {
      expr = genInspect.materializeIr (ownTableSubject "adjudication");
      expectedError.msg = exactly (ownTableRefusal "adjudication");
    };

    # `adjudication` is refused by `i.query` in ANY position: no node or edge key derives its row, so
    # a witness for it would be invented. `i.show` lists it (`ci/tests/adjudication.nix`).
    test-query-refuses-adjudication-in-from = {
      expr = admitted.inspector.query "SELECT outcome FROM adjudication";
      expectedError.msg = exactly adjudicationRefusal;
    };
    test-query-refuses-adjudication-in-a-join = {
      expr = admitted.inspector.query "SELECT e.src FROM edge e JOIN adjudication a ON e.label = a.outcome";
      expectedError.msg = exactly adjudicationRefusal;
    };

    # ── THE GRAMMAR HAS NO `NOT` ──
    # `./tests/nulls.nix` reads a comparison with null as false at the atom, which keeps SQL's rows
    # only while `AND` and `OR` are the combinators: `NOT` maps UNKNOWN to UNKNOWN but false to true.
    # The refusal pinned here is what keeps that reading exact; a parser that admits `NOT` turns this
    # cell red, and the executor must then carry three values. `IS NOT NULL` is its live control, in
    # `./tests/nulls.nix`.
    test-a-prefix-not-is-refused-by-the-parser = {
      expr = builtins.deepSeq (genInspect.parseSql "SELECT name FROM bell WHERE NOT zone = 'a'") true;
      expectedError.msg = exactly "sql-parser: expected column reference, got keyword";
    };
    test-a-prefix-not-before-parentheses-is-refused-by-the-parser = {
      expr = builtins.deepSeq (genInspect.parseSql "SELECT name FROM bell WHERE NOT (zone = 'a')") true;
      expectedError.msg = exactly "sql-parser: expected column reference, got keyword";
    };

    # ── NULL IN A LIST, AND AN ORDERING OVER VALUES THAT HAVE NONE ──
    # A bare NULL was read as the text 'NULL'; a number after LIKE and each ordering aborted inside Nix.
    # `NOT IN` is pinned because serving a NULL beside a value is right only while nothing negates it.
    test-a-list-of-null-alone-is-refused-pointing-to-is-null = {
      expr = builtins.deepSeq (genInspect.parseSql "SELECT name FROM bell WHERE zone IN (NULL, null)") true;
      expectedError.msg = exactly "sql-parser: IN (NULL) is never true; use IS NULL to select the rows without a value";
    };
    test-not-in-is-refused-by-the-parser = {
      expr = builtins.deepSeq (genInspect.parseSql "SELECT name FROM bell WHERE zone NOT IN ('a', NULL)") true;
      expectedError.msg = exactly "sql-parser: unexpected operator 'NOT' in WHERE clause";
    };
    test-a-number-as-a-like-pattern-is-refused-by-name = {
      expr = builtins.deepSeq (genInspect.parseSql "SELECT name FROM bell WHERE zone LIKE 5") true;
      expectedError.msg = exactly "sql-parser: LIKE takes a text pattern, got 5; quote it: LIKE '5'";
    };
    test-a-boolean-as-a-like-pattern-is-refused-by-name = {
      expr = builtins.deepSeq (genInspect.parseSql "SELECT name FROM bell WHERE zone LIKE true") true;
      expectedError.msg = exactly "sql-parser: LIKE takes a text pattern, got TRUE; quote it: LIKE 'TRUE'";
    };
    test-like-null-is-refused-pointing-to-is-null = {
      expr = builtins.deepSeq (genInspect.parseSql "SELECT name FROM bell WHERE zone LIKE NULL") true;
      expectedError.msg = exactly "sql-parser: LIKE NULL is never true; use IS NULL to select the rows without a value";
    };
    test-a-number-ordered-against-a-text-is-refused-by-name = {
      expr = genInspect.evalQuery (genInspect.parseSql "SELECT name FROM reel WHERE size < 'a'") {
        reel.r = {
          size = 3;
        };
      };
      expectedError.msg = exactly "gen-inspect: `size < 'a'` puts a number against a text, which have no order; an ordering compares two numbers or two texts";
    };
    test-a-qualified-text-ordered-against-a-number-is-refused-by-name = {
      expr = genInspect.evalQuery (genInspect.parseSql "SELECT name FROM reel WHERE reel.zone >= 3") {
        reel.r = {
          zone = "a";
        };
      };
      expectedError.msg = exactly "gen-inspect: `reel.zone >= 3` puts a text against a number, which have no order; an ordering compares two numbers or two texts";
    };
    test-two-booleans-have-no-order = {
      expr = genInspect.evalQuery (genInspect.parseSql "SELECT name FROM reel WHERE lit > FALSE") {
        reel.r = {
          lit = true;
        };
      };
      expectedError.msg = exactly "gen-inspect: `lit > FALSE` puts a boolean against a boolean, which have no order; an ordering compares two numbers or two texts";
    };
    test-the-witness-entry-refuses-the-ordering-by-name = {
      expr = q "SELECT name FROM tocsin WHERE name > 3";
      expectedError.msg = exactly "gen-inspect: `name > 3` puts a text against a number, which have no order; an ordering compares two numbers or two texts";
    };

    # ── `verdicts`: every refusal names the reading. The answers are `./tests/verdicts.nix`'s. ──
    test-verdicts-refuses-a-model-that-is-not-a-result-record = {
      expr = genInspect.verdicts {
        model = { inherit (genProgram) model; };
        declarations = [ ];
      };
      expectedError.msg = exactly "gen-inspect.verdicts: `model` is not a gen-program result record; missing field(s): resolve, rules, complete, verdict, trueAtoms, undefinedAtoms, falseAtoms, withheldAtoms";
    };
    test-verdicts-refuses-a-model-that-is-not-a-set = {
      expr = genInspect.verdicts {
        model = [ ];
        declarations = [ ];
      };
      expectedError.msg = exactly "gen-inspect.verdicts: `model` is not a gen-program result record but a value of type list";
    };
    test-verdicts-refuses-declarations-that-are-no-list = {
      expr = genInspect.verdicts {
        model = verdictModel;
        declarations = { };
      };
      expectedError.msg = exactly "gen-inspect.verdicts: `declarations` is a list of declarations, not a value of type set";
    };
    test-verdicts-refuses-a-declaration-with-no-head = {
      expr =
        (genInspect.verdicts {
          model = verdictModel;
          declarations = [ { relata = [ ]; } ];
        } [ "a" ]).atoms.a.nodes;
      expectedError.msg = exactly "gen-inspect.verdicts: every declaration is a set with a string `head`";
    };
    test-verdicts-refuses-one-atom-given-for-the-list = {
      expr = genInspect.verdicts {
        model = verdictModel;
        declarations = [ ];
      } "a";
      expectedError.msg = exactly "gen-inspect.verdicts: the atoms are a list of strings, not a value of type string";
    };
    test-verdicts-refuses-an-atom-that-is-no-string = {
      expr =
        genInspect.verdicts
          {
            model = verdictModel;
            declarations = [ ];
          }
          [
            "a"
            1
          ];
      expectedError.msg = exactly "gen-inspect.verdicts: an atom is a string, and the list holds a value of type int";
    };
    test-verdicts-refuses-an-unknown-argument = {
      expr = genInspect.verdicts {
        model = verdictModel;
        declarations = [ ];
        atoms = [ ];
      };
      expectedError.msg = exactly (
        refusals.unknownOption "gen-inspect.verdicts" [ "model" "declarations" ] "atoms"
      );
    };

    # ── `diff` ──
    test-diff-refuses-an-inspector-given-for-its-facts = {
      expr = genInspect.diff {
        before = admitted.inspector;
        after = admitted.inspector.facts;
      };
      expectedError.msg = exactly "gen-inspect.diff: `before` is not a snapshot; missing field(s): nodes, edges, origins";
    };
    test-diff-refuses-a-snapshot-missing-one-field = {
      expr = genInspect.diff {
        before = admitted.inspector.facts;
        after = removeAttrs admitted.inspector.facts [ "origins" ];
      };
      expectedError.msg = exactly "gen-inspect.diff: `after` is not a snapshot; missing field(s): origins";
    };
    test-diff-refuses-an-operand-that-is-no-set = {
      expr = genInspect.diff {
        before = [ ];
        after = admitted.inspector.facts;
      };
      expectedError.msg = exactly "gen-inspect.diff: `before` is not a snapshot with nodes, edges, origins but a value of type list";
    };
    # An unsettled answer is refused upstream and never read as absence, even by a caller who asks
    # only for the nodes.
    test-diff-does-not-catch-the-undefined-head-refusal = {
      expr =
        (genInspect.diff {
          before = admitted.inspector.facts;
          after = cycleIr;
        }).added.nodes;
      expectedError.msg =
        "^" + genPrelude.escapeRegex "gen-program.ruleEdges: 'reach:a:b' is UNDEFINED (U)";
    };
    test-diff-does-not-catch-the-growing-relation-refusal = {
      expr =
        (genInspect.diff {
          before = growingIr;
          after = admitted.inspector.facts;
        }).added.nodes;
      expectedError.msg = contains "gen-program.ruleEdges: the relation is still growing (complete = false)";
    };
  };
}
