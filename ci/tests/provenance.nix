# PROVENANCE THROUGH A COMPILED QUERY.
#
# `i.query` answers SPJRU with minimal why-provenance, Irr(K_Why) (Cheney, Chiticariu & Tan 2009
# Prop 5.7): one row per distinct projected tuple, carrying `witness`, the minimal sets of IR node
# and edge keys under which the row holds. `i.show` is the display entry and carries no witness;
# `i.kept` is the IR′ the answer needs. Keys: a node is `{ kind; id; }`, an edge
# `{ edge = label; from = src; to = dst; }`. The refusals (LEFT JOIN, ORDER BY, LIMIT, two kinds) are
# asserted by message in `ci/tests-error.nix`; the cells here are their live controls.
#
# Every fixture is a subject whose edges are DATA, so an edge whose source is no registered node is
# kept: F2's `q` and F6's `a b c d` are endpoints only.
{ genInspect, genScope, ... }:
let
  subjectOf = nodes: edges: {
    register.vertex = builtins.listToAttrs (
      map (n: {
        name = n;
        value = { };
      }) nodes
    );
    relations = builtins.foldl' (
      acc: e:
      let
        l = builtins.elemAt e 0;
        s = builtins.elemAt e 1;
      in
      acc
      // {
        ${l} = (acc.${l} or { }) // {
          ${s} = ((acc.${l} or { }).${s} or [ ]) ++ [ (builtins.elemAt e 2) ];
        };
      }
    ) { } edges;
    declarations = [ ];
    model.verdict = _: "false";
    minted = {
      nodes = { };
      edges = [ ];
    };
  };
  inspect = nodes: edges: genInspect.mkInspector (subjectOf nodes edges);
  e = l: s: d: {
    edge = l;
    from = s;
    to = d;
  };
  v = id: {
    kind = "vertex";
    inherit id;
  };
  strip = map (r: removeAttrs r [ "witness" ]);
  witnessOf =
    rows: s: d:
    map (r: r.witness) (builtins.filter (r: r.src == s && r.dst == d) rows);

  # F1: a → b, then b → c and b → d, three labels.
  f1 =
    inspect
      [ "a" "b" "c" "d" ]
      [
        [
          "l"
          "a"
          "b"
        ]
        [
          "m"
          "b"
          "c"
        ]
        [
          "n"
          "b"
          "d"
        ]
      ];
  # F2: s → q with q unregistered; z isolated.
  f2 =
    inspect
      [ "s" "z" ]
      [
        [
          "l"
          "s"
          "q"
        ]
      ];
  # F3: a cycle a → b → a beside two paths s → d.
  f3 =
    inspect
      [ "a" "b" "d" "s" ]
      [
        [
          "e"
          "s"
          "a"
        ]
        [
          "e"
          "s"
          "d"
        ]
        [
          "e"
          "a"
          "b"
        ]
        [
          "e"
          "a"
          "d"
        ]
        [
          "e"
          "b"
          "a"
        ]
      ];
  # F6: two labels; b and c are touched only by `m` edges, so only an unfiltered base names them.
  f6 =
    inspect
      [ "s" "z" ]
      [
        [
          "l"
          "s"
          "a"
        ]
        [
          "m"
          "s"
          "b"
        ]
        [
          "m"
          "c"
          "s"
        ]
        [
          "l"
          "a"
          "d"
        ]
      ];
  # C9: a chain of k diamonds v_i → x_i, y_i → v_{i+1}; v_0 reaches v_k by 2^k simple paths.
  chain =
    k:
    let
      r = builtins.genList (i: i) k;
      vx = i: "v${toString i}";
    in
    inspect
      (
        map vx (builtins.genList (i: i) (k + 1))
        ++ map (i: "x${toString i}") r
        ++ map (i: "y${toString i}") r
      )
      (
        builtins.concatMap (i: [
          [
            "e"
            (vx i)
            "x${toString i}"
          ]
          [
            "e"
            (vx i)
            "y${toString i}"
          ]
          [
            "e"
            "x${toString i}"
            (vx (i + 1))
          ]
          [
            "e"
            "y${toString i}"
            (vx (i + 1))
          ]
        ]) r
      );
  fromV0 = "SELECT src, dst FROM reaches WHERE via = '*' AND src = 'v0'";

  qJoin = "SELECT e.src, e.dst FROM edge e JOIN edge f ON e.dst = f.src";
  qAll = "SELECT src, dst FROM reaches WHERE via = '*'";
  # Q over i.kept (W Q): `compile` and the witness-bearing executor over the AST that already passed
  # the door over I (the door reads its columns off rows, so an emptied table would refuse).
  overKept =
    i: q:
    let
      routed = genInspect.compile (genInspect.checkQuery (genInspect.parseSql q) i.facts) (
        i.kept (i.query q)
      );
    in
    genInspect.evalWitnessed routed.annotations routed.ast routed.tables;
  # `i.query`'s own route with every `reaches` row's annotation planted to throw, so a forced witness
  # reads red by its message; `ci/tests-error.nix` forces it and asserts the message.
  plantedQuery =
    i: q:
    let
      routed = genInspect.compile (genInspect.checkQuery (genInspect.parseSql q) i.facts) i.facts;
    in
    genInspect.evalWitnessed (builtins.mapAttrs (
      _: builtins.mapAttrs (_: _: throw "gen-inspect: the witness was forced")
    ) routed.annotations) routed.ast routed.tables;
  walk =
    ir: label: from:
    builtins.sort builtins.lessThan (
      map (a: a.node)
        (genScope.resolve {
          wf = genScope.wellFormed {
            alphabet = ir.labels;
            expression = genScope.wfl.star (genScope.wfl.lit label);
          };
          dataFilter = _: true;
        } ir.graph from).answers
    );
in
{
  flake.tests.provenance = {
    # C1: a fan-out join merges into one row whose witness keeps both branches.
    test-a-join-that-fans-out-is-one-row-with-both-witnesses = {
      expr = f1.query qJoin;
      expected = [
        {
          src = "a";
          dst = "b";
          witness = [
            [
              (e "l" "a" "b")
              (e "m" "b" "c")
            ]
            [
              (e "l" "a" "b")
              (e "n" "b" "d")
            ]
          ];
        }
      ];
    };

    # C2: the reflexive base is the why-provenance of `s ∈ dom` — the node if registered, or any edge
    # it is an endpoint of — and never `[ [ ] ]`.
    test-a-reflexive-reach-is-witnessed-by-its-domain-membership = {
      expr = f2.query qAll;
      expected = [
        {
          src = "q";
          dst = "q";
          witness = [ [ (e "l" "s" "q") ] ];
        }
        {
          src = "s";
          dst = "q";
          witness = [ [ (e "l" "s" "q") ] ];
        }
        {
          src = "s";
          dst = "s";
          witness = [
            [ (e "l" "s" "q") ]
            [ (v "s") ]
          ];
        }
        {
          src = "z";
          dst = "z";
          witness = [ [ (v "z") ] ];
        }
      ];
    };
    # C2, F6: under a labelled `via` the base still reads EVERY IR edge, because the domain does. The
    # label-filtered base would give (s,s) = [[l:s:a],[v:s]] and lose (b,b) and (c,c).
    test-a-labelled-reach-keeps-the-unfiltered-base = {
      expr =
        let
          rows = f6.query "SELECT src, dst FROM reaches WHERE via = 'l'";
        in
        {
          count = builtins.length rows;
          ss = witnessOf rows "s" "s";
          bb = witnessOf rows "b" "b";
          cc = witnessOf rows "c" "c";
        };
      expected = {
        count = 9;
        ss = [
          [
            [ (e "l" "s" "a") ]
            [ (e "m" "c" "s") ]
            [ (e "m" "s" "b") ]
            [ (v "s") ]
          ]
        ];
        bb = [ [ [ (e "m" "s" "b") ] ] ];
        cc = [ [ [ (e "m" "c" "s") ] ] ];
      };
    };

    # C3: the IR′ the answer names reproduces the answer.
    test-the-kept-ir-reproduces-a-reach = {
      expr = strip (overKept f2 qAll) == strip (f2.query qAll);
      expected = true;
    };
    test-the-kept-ir-reproduces-a-join = {
      expr = strip (overKept f1 qJoin) == strip (f1.query qJoin);
      expected = true;
    };
    test-the-kept-ir-keeps-an-edge-whose-endpoint-is-no-node = {
      expr =
        let
          kept = f2.kept (f2.query qAll);
        in
        {
          nodes = map (n: n.id) kept.nodes;
          edges = builtins.attrNames kept.origins;
        };
      expected = {
        nodes = [
          "s"
          "z"
        ];
        edges = [
          (builtins.toJSON [
            "l"
            "s"
            "q"
          ])
        ];
      };
    };
    # The parity arm: over the IR′, the graph walk agrees with `reaches`. Lifting over the witness
    # node ids alone would refuse the walk (C1's witness names edges only).
    test-the-kept-ir-walks-as-it-answers = {
      expr =
        let
          kept = f1.kept (f1.query qJoin);
        in
        {
          walk = walk kept "l" "a";
          query = map (r: r.dst) (
            builtins.filter (r: r.src == "a") (
              strip (overKept f1 "SELECT src, dst FROM reaches WHERE via = 'l'")
            )
          );
        };
      expected = {
        walk = [
          "a"
          "b"
        ];
        query = [
          "a"
          "b"
        ];
      };
    };

    # C4: a cycle is absorbed; two paths are two witnesses.
    test-a-cyclic-reach-has-its-minimal-witnesses = {
      expr = f3.query "SELECT src, dst FROM reaches WHERE via = '*' AND src = 's'";
      expected = [
        {
          src = "s";
          dst = "a";
          witness = [ [ (e "e" "s" "a") ] ];
        }
        {
          src = "s";
          dst = "b";
          witness = [
            [
              (e "e" "a" "b")
              (e "e" "s" "a")
            ]
          ];
        }
        {
          src = "s";
          dst = "d";
          witness = [
            [
              (e "e" "a" "d")
              (e "e" "s" "a")
            ]
            [ (e "e" "s" "d") ]
          ];
        }
        {
          src = "s";
          dst = "s";
          witness = [
            [ (e "e" "s" "a") ]
            [ (e "e" "s" "d") ]
            [ (v "s") ]
          ];
        }
      ];
    };

    # C5's and C6's live controls: `show` answers what `query` refuses, without a witness, and the
    # same queries without the clause answer through `query`.
    test-show-answers-a-left-join-without-a-witness = {
      expr = f1.show "SELECT e.dst, f.label FROM edge e LEFT JOIN edge f ON e.dst = f.src WHERE e.src = 'b'";
      expected = [
        {
          dst = "c";
          label = null;
        }
        {
          dst = "d";
          label = null;
        }
      ];
    };
    test-the-inner-join-answers-through-query = {
      expr = f1.query "SELECT e.dst, f.label FROM edge e JOIN edge f ON e.dst = f.src WHERE e.src = 'a'";
      expected = [
        {
          dst = "b";
          label = "m";
          witness = [
            [
              (e "l" "a" "b")
              (e "m" "b" "c")
            ]
          ];
        }
        {
          dst = "b";
          label = "n";
          witness = [
            [
              (e "l" "a" "b")
              (e "n" "b" "d")
            ]
          ];
        }
      ];
    };
    test-show-answers-a-limit = {
      expr = f1.show "SELECT src FROM edge LIMIT 1";
      expected = [ { src = "a"; } ];
    };
    test-the-unlimited-query-answers-as-a-set = {
      expr = strip (f1.query "SELECT src FROM edge");
      expected = [
        { src = "a"; }
        { src = "b"; }
      ];
    };

    # The live controls of the `witness`-column refusal (`../tests-error.nix`): without the attribute
    # the same shape serves through `i.query`, star included, and `i.show` serves the attribute's values.
    test-a-star-without-a-witness-column-serves-through-query = {
      expr =
        (genInspect.mkInspector {
          register.bell = {
            tenor.weight = 1;
            treble.weight = 2;
          };
          relations = { };
          declarations = [ ];
          model.verdict = _: "false";
          minted = {
            nodes = { };
            edges = [ ];
          };
        }).query
          "SELECT * FROM bell";
      expected = [
        {
          kind = "bell";
          name = "tenor";
          weight = 1;
          witness = [
            [
              {
                kind = "bell";
                id = "tenor";
              }
            ]
          ];
        }
        {
          kind = "bell";
          name = "treble";
          weight = 2;
          witness = [
            [
              {
                kind = "bell";
                id = "treble";
              }
            ]
          ];
        }
      ];
    };
    test-show-serves-a-user-witness-column = {
      expr =
        let
          i = genInspect.mkInspector {
            register.bell = {
              tenor.witness = "alpha";
              treble.witness = "beta";
            };
            relations = { };
            declarations = [ ];
            model.verdict = _: "false";
            minted = {
              nodes = { };
              edges = [ ];
            };
          };
        in
        {
          explicit = i.show "SELECT name, witness FROM bell ORDER BY name";
          star = i.show "SELECT * FROM bell ORDER BY name";
        };
      expected = {
        explicit = [
          {
            name = "tenor";
            witness = "alpha";
          }
          {
            name = "treble";
            witness = "beta";
          }
        ];
        star = [
          {
            kind = "bell";
            name = "tenor";
            witness = "alpha";
          }
          {
            kind = "bell";
            name = "treble";
            witness = "beta";
          }
        ];
      };
    };
    # The over-refusal arm: a `witness` attribute the projection does not read leaves the query answering.
    test-an-unprojected-witness-attribute-leaves-query-answering = {
      expr = strip (
        (genInspect.mkInspector {
          register.bell = {
            tenor.witness = "alpha";
            treble.witness = "beta";
          };
          relations = { };
          declarations = [ ];
          model.verdict = _: "false";
          minted = {
            nodes = { };
            edges = [ ];
          };
        }).query
          "SELECT name FROM bell"
      );
      expected = [
        { name = "tenor"; }
        { name = "treble"; }
      ];
    };

    # The unplanted arms of the own-`name`/`kind` refusal (`../tests-error.nix`). A copy that is a
    # string exactly equal to the canonical value serves in every clause: the gen-schema shape, whose
    # every instance carries `name` equal to its id, and so the corpus's C25.
    test-an-own-name-and-kind-equal-to-the-canonical-serve = {
      expr =
        let
          i = genInspect.mkInspector {
            register = {
              bell = {
                tenor = {
                  name = "tenor";
                  kind = "bell";
                  weight = 1;
                };
                treble = {
                  name = "treble";
                  weight = 2;
                };
              };
              clapper.c1 = {
                name = "c1";
                weight = 1;
                bell = "tenor";
              };
            };
            relations = { };
            declarations = [ ];
            model.verdict = _: "false";
            minted = {
              nodes = { };
              edges = [ ];
            };
          };
        in
        {
          name = strip (i.query "SELECT name FROM bell");
          kind = strip (i.query "SELECT kind FROM bell");
          where = i.show "SELECT weight FROM bell WHERE name = 'tenor'";
          order = i.show "SELECT weight FROM bell ORDER BY name";
          on = strip (i.query "SELECT b.name FROM clapper c JOIN bell b ON b.name = c.bell");
          star = i.show "SELECT * FROM bell ORDER BY name";
        };
      expected = {
        name = [
          { name = "tenor"; }
          { name = "treble"; }
        ];
        kind = [ { kind = "bell"; } ];
        where = [ { weight = 1; } ];
        order = [
          { weight = 1; }
          { weight = 2; }
        ];
        on = [ { name = "tenor"; } ];
        star = [
          {
            kind = "bell";
            name = "tenor";
            weight = 1;
          }
          {
            kind = "bell";
            name = "treble";
            weight = 2;
          }
        ];
      };
    };
    # A query that does not read the colliding column forces nothing of it, nor of any other
    # attribute it does not read: `poison` throws if forced, and the witness reads no checked column.
    test-an-unread-own-name-and-kind-force-nothing = {
      expr =
        let
          i = genInspect.mkInspector {
            register = {
              bell.tenor = {
                name = "alpha";
                kind = "heavy";
                weight = 1;
                poison = throw "gen-inspect-test: an unread attribute was forced";
              };
              clapper.c1.weight = 1;
            };
            relations = { };
            declarations = [ ];
            model.verdict = _: "false";
            minted = {
              nodes = { };
              edges = [ ];
            };
          };
        in
        {
          query = i.query "SELECT weight FROM bell";
          show = i.show "SELECT weight FROM bell WHERE weight = 1";
          joined = strip (i.query "SELECT c.name FROM clapper c JOIN bell b ON b.weight = c.weight");
          kept = map (n: n.attrs.name) (builtins.filter (n: n.kind == "bell") i.facts.nodes);
        };
      expected = {
        query = [
          {
            weight = 1;
            witness = [
              [
                {
                  kind = "bell";
                  id = "tenor";
                }
              ]
            ];
          }
        ];
        show = [ { weight = 1; } ];
        joined = [ { name = "c1"; } ];
        kept = [ "alpha" ];
      };
    };
    # A row the query does not reach is not checked: `WHERE weight = 2` keeps `treble` alone, so
    # `tenor`'s unequal copy is never read.
    test-a-row-the-query-does-not-reach-is-not-checked = {
      expr =
        let
          i = genInspect.mkInspector {
            register.bell = {
              tenor = {
                name = "alpha";
                weight = 1;
              };
              treble = {
                name = "treble";
                weight = 2;
              };
            };
            relations = { };
            declarations = [ ];
            model.verdict = _: "false";
            minted = {
              nodes = { };
              edges = [ ];
            };
          };
        in
        {
          query = strip (i.query "SELECT name FROM bell WHERE weight = 2");
          show = i.show "SELECT name FROM bell WHERE weight = 2";
        };
      expected = {
        query = [ { name = "treble"; } ];
        show = [ { name = "treble"; } ];
      };
    };

    # C7's live control: disjoint kinds materialize.
    test-disjoint-kinds-materialize = {
      expr =
        builtins.length
          (genInspect.materializeIr {
            register = {
              k1.x = { };
              k2.y = { };
            };
            relations = { };
            declarations = [ ];
            model.verdict = _: "false";
            minted = {
              nodes = { };
              edges = [ ];
            };
          }).nodes;
      expected = 2;
    };

    # C9: on k = 8 diamonds, v0 reaches v8 by exactly 2^8 minimal witnesses of 16 edges each.
    test-a-diamond-chain-has-exponentially-many-witnesses = {
      expr =
        let
          w = builtins.head (witnessOf ((chain 8).query fromV0) "v0" "v8");
        in
        {
          count = builtins.length w;
          sizes = builtins.attrNames (
            builtins.listToAttrs (
              map (s: {
                name = toString (builtins.length s);
                value = null;
              }) w
            )
          );
        };
      expected = {
        count = 256;
        sizes = [ "16" ];
      };
    };
    # …and the rows are computed without it: on k = 16 (65536 witnesses) the unforced rows complete.
    test-the-witness-is-computed-only-when-forced = {
      expr = builtins.deepSeq (strip ((chain 16).query fromV0)) (
        builtins.length ((chain 16).query fromV0)
      );
      expected = 49;
    };
    # …and by a red, not by cost: every witness throws if forced, and the unforced rows complete as
    # `i.query`'s own plain rows.
    test-an-unforced-witness-is-never-computed = {
      expr = builtins.deepSeq (strip (plantedQuery (chain 2) fromV0)) (
        strip (plantedQuery (chain 2) fromV0)
      );
      expected = strip ((chain 2).query fromV0);
    };

    # C10: `why` on an IR key, and the `why` column on `edge`, are unchanged.
    test-why-on-an-ir-key-is-its-origin = {
      expr = f1.why (
        builtins.toJSON [
          "l"
          "a"
          "b"
        ]
      );
      expected = {
        declarations = [ { site = "relations.l.a"; } ];
        facts = [ ];
        derivations = [ ];
        promotions = [ ];
      };
    };
  };
}
