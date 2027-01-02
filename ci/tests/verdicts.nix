# `verdicts`: ONE RECORD PER ASKED ATOM OF A SOLVED MODEL — true, false, undefined and withheld kept
# apart, absence from the program in `inBase`, a derivation for a settled true atom alone, and node ids
# from bound declarations alone.
#
# The first program is an access list: hosts in two environments, one rule, one quarantined database.
# The refusal messages are `../tests-error.nix`'s.
{
  genInspect,
  genProgram,
  ...
}:
let
  inherit (genInspect) verdicts;

  hosts = {
    web-dev-east = {
      env = "dev";
      role = "webserver";
    };
    web-prod-east = {
      env = "prod";
      role = "webserver";
    };
    web-prod-west = {
      env = "prod";
      role = "webserver";
    };
    db-dev-east = {
      env = "dev";
      role = "database";
    };
    db-prod-east = {
      env = "prod";
      role = "database";
    };
    db-prod-west = {
      env = "prod";
      role = "database";
      quarantined = true;
    };
  };
  names = builtins.attrNames hosts;
  withRole = role: builtins.filter (h: hosts.${h}.role == role) names;
  fact = head: relata: { inherit head relata; };
  facts =
    map (h: fact "role:${hosts.${h}.role}:${h}" [ h ]) names
    ++ builtins.concatMap (
      w:
      builtins.concatMap (
        d:
        if hosts.${w}.env == hosts.${d}.env then
          [
            (fact "sameEnv:${w}:${d}" [
              w
              d
            ])
          ]
        else
          [ ]
      ) (withRole "database")
    ) (withRole "webserver")
    ++ map (h: fact "quarantined:${h}" [ h ]) (
      builtins.filter (h: hosts.${h}.quarantined or false) names
    );
  rules = builtins.concatMap (
    w:
    map (d: {
      head = "reaches:${w}:${d}";
      label = "reaches";
      pos = [
        "role:webserver:${w}"
        "role:database:${d}"
        "sameEnv:${w}:${d}"
      ];
      neg = [ "quarantined:${d}" ];
      relata = [
        w
        d
      ];
    }) (withRole "database")
  ) (withRole "webserver");
  declarations = facts ++ rules;

  solve =
    frozen: decls: extra:
    genProgram.model (
      {
        prior = null;
        program = genProgram.program frozen decls;
        interpretation = [ ];
        complete = true;
      }
      // extra
    );
  model = solve names declarations { };

  read =
    ds: atoms:
    verdicts {
      inherit model;
      declarations = ds;
    } atoms;

  east = "reaches:web-prod-east:db-prod-east";
  west = "reaches:web-prod-east:db-prod-west";
  dev = "reaches:web-dev-east:db-prod-east";
  role = "role:webserver:web-dev-east";
  absent = "nope:nope";
  asked = [
    east
    west
    dev
    role
    absent
  ];
  report = read declarations asked;

  # Everything of a record but the rule keys and the derivations, which have their own cells.
  brief = r: {
    inherit (r)
      verdict
      flag
      inBase
      evidence
      nodes
      ;
    rules = builtins.length r.rules;
    derivations = r ? derivations;
  };

  # ── TWO HEADS THAT NEGATE EACH OTHER ──
  cycle = [
    {
      head = "p";
      label = "l";
      neg = [ "q" ];
      relata = [
        "a"
        "b"
      ];
    }
    {
      head = "q";
      neg = [ "p" ];
      relata = [ ];
    }
  ];
  cycleModel = solve [
    "a"
    "b"
  ] cycle { };

  # ── A GROWING RELATION: `x` asserted, `y` derived from it ──
  chain = [
    {
      head = "y";
      pos = [ "x" ];
      relata = [ ];
    }
  ];
  assertedX = complete: {
    inherit complete;
    interpretation = [
      {
        atom = "x";
        verdict = "true";
      }
    ];
  };

  # One head declared twice with one rule and two relata, and once with agreeing relata.
  twice = second: [
    {
      head = "m";
      relata = [
        "a"
        "b"
      ];
    }
    {
      head = "m";
      relata = second;
    }
  ];
  twiceNodes =
    second:
    let
      ds = twice second;
    in
    (verdicts {
      model = solve [
        "a"
        "b"
        "c"
      ] ds { };
      declarations = ds;
    } [ "m" ]).atoms.m.nodes;

  # A rule for `east`'s head that the model was not solved from.
  unbound = {
    head = east;
    label = "reaches";
    pos = [ "role:webserver:web-prod-east" ];
    relata = [
      "x"
      "y"
    ];
  };

  promoted = [
    {
      head = "seam";
      promote = "seam";
      relata = {
        to = "b";
        from = "a";
      };
    }
  ];

  # ── THE BOMBS: a value that throws, placed where an answer that was not asked for would read it ──
  poisoned = model // {
    verdict = a: if a == "sameEnv:web-prod-west:db-prod-east" then throw "read" else model.verdict a;
  };
  armed = declarations ++ [
    {
      head = "reaches:web-prod-west:db-prod-east";
      pos = throw "read";
      relata = throw "read";
    }
    {
      head = "unasked";
      relata = throw "read";
    }
  ];
  answers = e: (builtins.tryEval (builtins.deepSeq e true)).success;
  askedUnder =
    m: ds: atom:
    (verdicts {
      model = m;
      declarations = ds;
    } [ atom ]).atoms.${atom};
in
{
  flake.tests.verdicts = {
    test-the-access-list-reads-atom-by-atom = {
      expr = {
        inherit (report) complete;
        atoms = builtins.mapAttrs (_: brief) report.atoms;
      };
      expected = {
        complete = true;
        atoms = {
          ${east} = {
            verdict = "true";
            flag = "T";
            inBase = true;
            evidence = "derivation";
            nodes = [
              "db-prod-east"
              "web-prod-east"
            ];
            rules = 1;
            derivations = true;
          };
          ${west} = {
            verdict = "false";
            flag = "T";
            inBase = true;
            evidence = "none";
            nodes = [
              "db-prod-west"
              "web-prod-east"
            ];
            rules = 1;
            derivations = false;
          };
          ${dev} = {
            verdict = "false";
            flag = "T";
            inBase = true;
            evidence = "none";
            nodes = [
              "db-prod-east"
              "web-dev-east"
            ];
            rules = 1;
            derivations = false;
          };
          ${role} = {
            verdict = "true";
            flag = "T";
            inBase = true;
            evidence = "derivation";
            nodes = [ "web-dev-east" ];
            rules = 1;
            derivations = true;
          };
          # A misspelt atom is answered, not refused: false, and in no part of the program.
          ${absent} = {
            verdict = "false";
            flag = "T";
            inBase = false;
            evidence = "none";
            nodes = [ ];
            rules = 0;
            derivations = false;
          };
        };
      };
    };

    test-a-derivation-is-the-whole-body-read-in-the-model = {
      expr = {
        rule = report.atoms.${east}.derivations;
        fact = report.atoms.${role}.derivations;
      };
      expected = {
        rule = [
          {
            rule = {
              head = east;
              pos = [
                "role:database:db-prod-east"
                "role:webserver:web-prod-east"
                "sameEnv:web-prod-east:db-prod-east"
              ];
              neg = [ "quarantined:db-prod-east" ];
            };
            fired = [
              {
                atom = "role:database:db-prod-east";
                sign = "pos";
                verdict = "true";
              }
              {
                atom = "role:webserver:web-prod-east";
                sign = "pos";
                verdict = "true";
              }
              {
                atom = "sameEnv:web-prod-east:db-prod-east";
                sign = "pos";
                verdict = "true";
              }
              {
                atom = "quarantined:db-prod-east";
                sign = "neg";
                verdict = "false";
              }
            ];
          }
        ];
        fact = [
          {
            rule = {
              head = role;
              pos = [ ];
              neg = [ ];
            };
            fired = [ ];
          }
        ];
      };
    };

    test-the-report-is-json-and-does-not-move-with-declaration-order = {
      expr =
        builtins.toJSON report == builtins.toJSON (
          read (builtins.genList (i: builtins.elemAt declarations (builtins.length declarations - 1 - i)) (
            builtins.length declarations
          )) asked
        );
      expected = true;
    };

    test-undefined-is-its-own-verdict = {
      expr =
        builtins.mapAttrs (_: brief)
          (verdicts
            {
              model = cycleModel;
              declarations = cycle;
            }
            [
              "p"
              "q"
              "r"
            ]
          ).atoms;
      expected = {
        p = {
          verdict = "undefined";
          flag = "U";
          inBase = true;
          evidence = "none";
          nodes = [
            "a"
            "b"
          ];
          rules = 1;
          derivations = false;
        };
        q = {
          verdict = "undefined";
          flag = "U";
          inBase = true;
          evidence = "none";
          nodes = [ ];
          rules = 1;
          derivations = false;
        };
        r = {
          verdict = "false";
          flag = "T";
          inBase = false;
          evidence = "none";
          nodes = [ ];
          rules = 0;
          derivations = false;
        };
      };
    };

    # The control of the cell above: the inspector still refuses that very model.
    test-control-the-inspector-still-refuses-the-undefined-head = {
      expr =
        (builtins.tryEval (
          builtins.deepSeq
            (genInspect.materializeIr {
              register.v = {
                a = { };
                b = { };
              };
              relations = { };
              declarations = cycle;
              model = cycleModel;
              minted = {
                nodes = { };
                edges = [ ];
              };
            }).origins
            true
        )).success;
      expected = false;
    };

    # A growing relation: derived, asserted and misspelt are all withheld, and `inBase` tells them apart.
    test-a-growing-relation-withholds = {
      expr =
        let
          r =
            verdicts
              {
                model = solve [ ] chain (assertedX false);
                declarations = chain;
              }
              [
                "x"
                "y"
                "z"
              ];
        in
        {
          inherit (r) complete;
          atoms = builtins.mapAttrs (_: a: {
            inherit (a)
              verdict
              flag
              inBase
              evidence
              ;
          }) r.atoms;
        };
      expected = {
        complete = false;
        atoms = {
          x = {
            verdict = "withheld";
            flag = "P";
            inBase = true;
            evidence = "none";
          };
          y = {
            verdict = "withheld";
            flag = "P";
            inBase = true;
            evidence = "none";
          };
          z = {
            verdict = "withheld";
            flag = "P";
            inBase = false;
            evidence = "none";
          };
        };
      };
    };

    # Served under a growing relation (no negation in its support): true, and no derivation offered.
    test-a-served-atom-of-a-growing-relation-has-no-derivation = {
      expr =
        brief
          (verdicts {
            model = solve [ ] (
              chain
              ++ [
                {
                  head = "x";
                  relata = [ ];
                }
              ]
            ) { complete = false; };
            declarations = chain;
          } [ "y" ]).atoms.y;
      expected = {
        verdict = "true";
        flag = "P";
        inBase = true;
        evidence = "none";
        nodes = [ ];
        rules = 1;
        derivations = false;
      };
    };

    # A declaration whose body differs from the rule in its negative part alone is not bound.
    test-a-declaration-differing-in-its-negative-body-names-no-node = {
      expr =
        let
          rule = {
            head = "e";
            pos = [ "x" ];
            neg = [ "q" ];
            relata = [
              "a"
              "b"
            ];
          };
          ds = [
            rule
            {
              head = "x";
              relata = [ ];
            }
          ];
          other = {
            head = "e";
            pos = [ "x" ];
            relata = [
              "c"
              "d"
            ];
          };
        in
        (verdicts {
          model = solve [
            "a"
            "b"
          ] ds { };
          declarations = ds ++ [ other ];
        } [ "e" ]).atoms.e.nodes;
      expected = [
        "a"
        "b"
      ];
    };

    test-one-head-with-many-rules-names-its-nodes = {
      expr =
        map
          (
            count:
            let
              ds = builtins.genList (i: {
                head = "h";
                pos = [ "f${toString i}" ];
                relata = [
                  "a"
                  "b"
                ];
              }) count;
              r =
                (verdicts {
                  model = solve [
                    "a"
                    "b"
                  ] ds { };
                  declarations = ds;
                } [ "h" ]).atoms.h;
            in
            {
              rules = builtins.length r.rules;
              inherit (r) nodes;
            }
          )
          [
            64
            256
          ];
      expected =
        map
          (rules: {
            inherit rules;
            nodes = [
              "a"
              "b"
            ];
          })
          [
            64
            256
          ];
    };

    # An asserted atom is true with no rule behind it, so no evidence is supplied.
    test-an-asserted-atom-is-true-with-no-derivation = {
      expr =
        builtins.mapAttrs (_: brief)
          (verdicts
            {
              model = solve [ ] chain (assertedX true);
              declarations = chain;
            }
            [
              "x"
              "y"
            ]
          ).atoms;
      expected = {
        x = {
          verdict = "true";
          flag = "T";
          inBase = true;
          evidence = "none";
          nodes = [ ];
          rules = 0;
          derivations = false;
        };
        y = {
          verdict = "true";
          flag = "T";
          inBase = true;
          evidence = "derivation";
          nodes = [ ];
          rules = 1;
          derivations = true;
        };
      };
    };

    # A declaration the model was not solved from names no node; the control is gen-program's own
    # edge reading refusing the same declarations.
    test-an-unbound-declaration-names-no-node = {
      expr = {
        nodes = (read (declarations ++ [ unbound ]) [ east ]).atoms.${east}.nodes;
        programRefuses = !(answers (genProgram.ruleEdges model (declarations ++ [ unbound ])).reached);
      };
      expected = {
        nodes = [
          "db-prod-east"
          "web-prod-east"
        ];
        programRefuses = true;
      };
    };

    test-bound-declarations-that-disagree-on-relata-name-no-node = {
      expr = {
        disagree = twiceNodes [
          "a"
          "c"
        ];
        agree = twiceNodes [
          "a"
          "b"
        ];
      };
      expected = {
        disagree = [ ];
        agree = [
          "a"
          "b"
        ];
      };
    };

    # Another model's declarations change no verdict and name no node.
    test-another-models-declarations-name-no-node = {
      expr = brief (read cycle [ east ]).atoms.${east};
      expected = {
        verdict = "true";
        flag = "T";
        inBase = true;
        evidence = "derivation";
        nodes = [ ];
        rules = 1;
        derivations = true;
      };
    };

    test-a-promoted-head-names-its-relata = {
      expr =
        (verdicts {
          model = solve [
            "a"
            "b"
          ] promoted { };
          declarations = promoted;
        } [ "seam" ]).atoms.seam.nodes;
      expected = [
        "a"
        "b"
      ];
    };

    test-no-atom-asked-and-an-atom-asked-twice = {
      expr = {
        none = (read declarations [ ]).atoms;
        twice =
          builtins.attrNames
            (read declarations [
              absent
              absent
            ]).atoms;
      };
      expected = {
        none = { };
        twice = [ absent ];
      };
    };

    # `poisoned` throws on one body atom of another head's rule: asking `east` never reads it, and
    # asking that head does.
    test-asking-one-atom-reads-no-other-atoms-derivation = {
      expr = {
        asked = (askedUnder poisoned declarations east).evidence;
        other = answers (askedUnder poisoned declarations "reaches:web-prod-west:db-prod-east");
      };
      expected = {
        asked = "derivation";
        other = false;
      };
    };

    test-an-unasked-declaration-is-never-read = {
      expr = {
        asked = (askedUnder model armed east).nodes;
        other = answers (askedUnder model armed "reaches:web-prod-west:db-prod-east");
      };
      expected = {
        asked = [
          "db-prod-east"
          "web-prod-east"
        ];
        other = false;
      };
    };

    # The relata are read only when `nodes` is.
    test-a-verdict-does-not-read-the-relata = {
      expr =
        let
          r = askedUnder model (
            declarations
            ++ [
              {
                head = role;
                relata = throw "read";
              }
            ]
          ) role;
        in
        {
          inherit (r) verdict evidence;
          nodes = answers r.nodes;
        };
      expected = {
        verdict = "true";
        evidence = "derivation";
        nodes = false;
      };
    };
  };
}
