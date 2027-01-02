# THE PUBLISHED SURFACE, THE EXECUTOR ROUTE, AND THE DEGENERATE CASE.
#
# ★ THE EXECUTOR ROUTE IS ASSERTED AS A CONTROL, NOT DESCRIBED. The compile rule sends `JOIN`,
# projection, `ORDER BY` and `LIMIT` to this library's own fold because gen-select has NEITHER a join
# NOR a comprehension — measured, its constructors yield nine tags and `sel ? join` is false. A
# builder told to compile a join into selectors is told to use a layer that has none. The cells below
# are what say those constructs ANSWER rather than refuse: without them, "a JOIN is not in the
# refused set" is a claim about a list rather than a fact about the library.
{
  genInspect,
  genScope,
  genSelect,
  admitted,
  reachFrom,
  ...
}:
let
  i = admitted.inspector;
  q = i.show;

  # THE DEGENERATE CASE: any gen-graph labeled value, through the EXPLICIT wrapper.
  plain = genInspect.fromGraph { } {
    nodes = [
      "hemony"
      "rudhall"
      "chiming"
    ];
    perLabel.enrolled =
      id:
      if id == "hemony" then
        [ "chiming" ]
      else if id == "rudhall" then
        [ "chiming" ]
      else
        [ ];
  };
in
{
  flake.tests.surface = {
    test-the-published-surface = {
      expr = builtins.attrNames genInspect;
      expected = [
        "astToSelector"
        "checkQuery"
        "compile"
        "diff"
        "evalQuery"
        "evalWitnessed"
        "fromGraph"
        "graphSubject"
        "materializeIr"
        "mkInspector"
        "parseSql"
        "render"
        "reservedNames"
        "selectIr"
        "tokenize"
        "verdicts"
      ];
    };

    # The text surface's check was `door` and is `checkQuery` (grammar P3 row 23). The old name is
    # absent, with no alias left behind; `checkQuery` answering in the same cell is the live control.
    test-the-old-name-door-is-absent-and-checkquery-answers = {
      expr = {
        door = genInspect ? door;
        checkQuery = builtins.isFunction genInspect.checkQuery;
      };
      expected = {
        door = false;
        checkQuery = true;
      };
    };

    # The IR operations are `selectIr` and `materializeIr`; gen-graph keeps `select` and
    # `materialize`. The old names are absent, with no alias left behind.
    test-the-ir-operations-replace-select-and-materialize = {
      expr = {
        selectIr = builtins.isFunction genInspect.selectIr;
        materializeIr = builtins.isFunction genInspect.materializeIr;
        select = genInspect ? select;
        materialize = genInspect ? materialize;
      };
      expected = {
        selectIr = true;
        materializeIr = true;
        select = false;
        materialize = false;
      };
    };

    # The export CALLED, not only present: a valid query against the admitted IR returns its own
    # AST, and an unknown table is not success. The second arm is what a pass-through cannot satisfy.
    test-checkquery-returns-a-valid-ast-and-refuses-an-unknown-table =
      let
        valid = genInspect.parseSql "SELECT name FROM tocsin WHERE weight = 'heavy'";
        unknown = genInspect.parseSql "SELECT name FROM anvil";
      in
      {
        expr = {
          valid = genInspect.checkQuery valid i.facts == valid;
          unknown =
            (builtins.tryEval (builtins.deepSeq (genInspect.checkQuery unknown i.facts) true)).success;
        };
        expected = {
          valid = true;
          unknown = false;
        };
      };

    test-an-inspector-publishes-facts-select-query-and-render = {
      expr = builtins.attrNames i;
      expected = [
        "facts"
        "kept"
        "parse"
        "query"
        "render"
        "select"
        "show"
        "why"
        "whyNot"
      ];
    };

    test-the-renderers = {
      expr = builtins.attrNames i.render;
      expected = [
        "dot"
        "json"
        "mermaid"
      ];
    };

    # ── THE EXECUTOR ROUTE. Each of these is a construct gen-select cannot express. ──
    #
    test-control-a-join-is-not-refused-it-routes-to-the-executor = {
      expr = q "SELECT t.name FROM tocsin t JOIN belfry b ON t.belfry = b.name WHERE t.weight = 'heavy'";
      expected = [
        { name = "angelus"; }
        { name = "bourdon"; }
      ];
    };

    # ★ THE SAME JOIN QUALIFIED BY TABLE NAME ANSWERS THE SAME ROWS. The copied executor's alias map
    # took an explicit alias only, so this form resolved both qualifiers to the unqualified fallback
    # and answered `[ ]` at exit 0. A table with no alias is now qualified by its own name.
    test-a-join-qualified-by-table-name-answers-as-the-aliased-form = {
      expr = q "SELECT tocsin.name FROM tocsin JOIN belfry ON tocsin.belfry = belfry.name WHERE tocsin.weight = 'heavy'";
      expected = [
        { name = "angelus"; }
        { name = "bourdon"; }
      ];
    };

    # The qualified and the unambiguous forms still serve: `weight` is carried by `tocsin` alone, and
    # `b.kind` is a qualified column of a distinct output name.
    test-control-qualified-and-unambiguous-columns-over-a-join-serve = {
      expr = q "SELECT t.name, weight, b.kind FROM tocsin t JOIN belfry b ON t.belfry = b.name WHERE weight = 'heavy'";
      expected = [
        {
          name = "angelus";
          weight = "heavy";
          kind = "belfry";
        }
        {
          name = "bourdon";
          weight = "heavy";
          kind = "belfry";
        }
      ];
    };

    # A lone `t.*` over a join is t's columns, not a refusal about `SELECT *`.
    test-a-lone-qualified-star-over-a-join-is-the-qualified-items-columns = {
      expr = q "SELECT t.* FROM tocsin t JOIN belfry b ON t.belfry = b.name WHERE t.weight = 'heavy'";
      expected = [
        {
          name = "angelus";
          kind = "tocsin";
          belfry = "lantern";
          weight = "heavy";
        }
        {
          name = "bourdon";
          kind = "tocsin";
          belfry = "campanile";
          weight = "heavy";
        }
      ];
    };

    # An unqualified ON column carried only by the joined item reads that item, as its qualified
    # spelling does (it answered `[ ]` at exit 0 while the qualified control answered 4).
    test-an-unqualified-on-column-the-joined-item-alone-carries-reads-that-item = {
      expr = {
        unqualified = q "SELECT b.name FROM belfry b JOIN tocsin t ON belfry = b.name";
        qualified = q "SELECT b.name FROM belfry b JOIN tocsin t ON t.belfry = b.name";
      };
      expected = {
        unqualified = [
          { name = "campanile"; }
          { name = "campanile"; }
          { name = "lantern"; }
          { name = "lantern"; }
        ];
        qualified = [
          { name = "campanile"; }
          { name = "campanile"; }
          { name = "lantern"; }
          { name = "lantern"; }
        ];
      };
    };

    # ORDER BY honours its qualifier and sorts an unprojected column by its value. Projected `t.name`
    # alone sorted by `t.name` whichever column was named, and an unprojected one as "" (a no-op sort).
    test-order-by-honours-its-qualifier-and-an-unprojected-column = {
      expr = {
        qualified = q "SELECT t.name FROM tocsin t JOIN belfry b ON t.belfry = b.name ORDER BY b.name";
        unprojected = q "SELECT name FROM tocsin ORDER BY belfry";
        projected = q "SELECT t.name FROM tocsin t JOIN belfry b ON t.belfry = b.name ORDER BY t.weight";
      };
      expected = {
        qualified = [
          { name = "bourdon"; }
          { name = "tenor"; }
          { name = "angelus"; }
          { name = "sanctus"; }
        ];
        unprojected = [
          { name = "bourdon"; }
          { name = "tenor"; }
          { name = "angelus"; }
          { name = "sanctus"; }
        ];
        projected = [
          { name = "angelus"; }
          { name = "bourdon"; }
          { name = "sanctus"; }
          { name = "tenor"; }
        ];
      };
    };

    test-control-order-by-and-limit-route-to-the-executor = {
      expr = q "SELECT name FROM tocsin ORDER BY name LIMIT 2";
      expected = [
        { name = "angelus"; }
        { name = "bourdon"; }
      ];
    };

    # A LEFT JOIN whose ON condition matches nothing: every left row survives, which is the whole
    # difference between LEFT JOIN and JOIN and is why the count is the fixture's tocsin count.
    test-control-a-left-join-keeps-the-unmatched-row = {
      expr = q "SELECT t.name FROM tocsin t LEFT JOIN chime c ON c.name = t.name";
      expected = [
        { name = "angelus"; }
        { name = "bourdon"; }
        { name = "sanctus"; }
        { name = "tenor"; }
      ];
    };

    test-control-a-boolean-closure-in-where-routes-to-gen-select = {
      expr = q "SELECT name FROM tocsin WHERE weight = 'heavy' AND belfry = 'lantern'";
      expected = [ { name = "angelus"; } ];
    };

    test-control-or-and-in-route-to-gen-select = {
      expr = {
        disjunction = builtins.length (
          q "SELECT name FROM tocsin WHERE weight = 'heavy' OR weight = 'light'"
        );
        membership = q "SELECT name FROM tocsin WHERE name IN ('bourdon', 'sanctus') ORDER BY name";
      };
      expected = {
        disjunction = 4;
        membership = [
          { name = "bourdon"; }
          { name = "sanctus"; }
        ];
      };
    };

    # THE RESERVED SET, published so a reader can see what no route serves. `reaches` and `why` left
    # it when the program route landed; path enumeration stays, permanently.
    test-the-reserved-constructs-are-published = {
      expr = genInspect.reservedNames;
      expected = [
        "path"
        "paths"
      ];
    };

    # ── THE DEGENERATE CASE ──
    # A gen-graph value is a subject with no rule half, reached through an EXPLICIT wrapper so the
    # missing-field refusal stays named for everything that is neither.
    test-a-plain-labeled-graph-materializes-with-no-rule-half = {
      expr = {
        nodes = builtins.length plain.facts.nodes;
        edges = builtins.length plain.facts.edges;
        rule = builtins.length (
          builtins.filter (e: (e.origin.derivations != [ ] || e.origin.promotions != [ ])) plain.facts.edges
        );
        inherit (plain.facts) labels;
        kinds = builtins.attrNames plain.facts.kinds;
      };
      expected = {
        nodes = 3;
        edges = 2;
        rule = 0;
        labels = [ "enrolled" ];
        kinds = [ "vertex" ];
      };
    };

    test-the-degenerate-case-is-queryable-and-walkable = {
      expr = {
        rows = plain.show "SELECT src, dst FROM edge ORDER BY src";
        walk = reachFrom plain.facts (genScope.wfl.lit "enrolled") "hemony";
      };
      expected = {
        rows = [
          {
            src = "hemony";
            dst = "chiming";
          }
          {
            src = "rudhall";
            dst = "chiming";
          }
        ];
        walk = [ "chiming" ];
      };
    };

    # gen-select is reached as a VALUE, never re-exported. The nine tags are the measurement the
    # compile rule rests on, asserted here so a change to that algebra shows up as a figure.
    test-the-selector-algebra-has-no-fixpoint-and-no-comprehension = {
      expr = {
        join = genSelect ? join;
        comprehension = genSelect ? comprehension;
        fix = genSelect ? fix;
        star = genSelect ? star;
      };
      expected = {
        join = false;
        comprehension = false;
        fix = false;
        star = true;
      };
    };

    test-gen-scope-supplies-the-walk = {
      expr = {
        resolve = genScope ? resolve;
        wellFormed = genScope ? wellFormed;
      };
      expected = {
        resolve = true;
        wellFormed = true;
      };
    };
  };
}
