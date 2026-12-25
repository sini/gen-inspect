# NULL: A MISSING ATTRIBUTE READS AS NULL, A COMPARISON WITH NULL IS NEVER TRUE, NULLS NEVER JOIN,
# AND `IS NULL` / `IS NOT NULL` SELECT THOSE ROWS.
#
# The rule is the owner's, verbatim: "A missing attribute reads as null. A comparison with null is
# never true, nulls never join, and IS NULL / IS NOT NULL select those rows." It is SQL's (ISO/IEC
# 9075-2 §8.2: a comparison with a null operand is UNKNOWN, and `WHERE` keeps a row only when its
# condition is TRUE). Before it, `zone != 'a'` kept the null rows, a null ON key joined every other
# null key, and an ordering comparison against null aborted the whole query.
#
# The grammar's combinators are `AND` and `OR` only. On Kleene's three values F < U < T, the map
# sending T to true and U, F to false is a homomorphism for both (the set {T} is a prime filter), so
# reading a null comparison as false at the atom gives exactly the rows SQL's three-valued `WHERE`
# gives, for every `AND`/`OR` tree. `NOT` breaks that (¬U = U, but ¬false = true) and the parser has
# no `NOT`: `ci/tests-error.nix` pins that refusal.
#
# The subject is a hand-built table map run through `evalQuery`, so every row's columns are stated
# here; the last two cells run the same rule through a real inspector's `show` and `query`.
{
  genInspect,
  genProgram,
  ...
}:
let
  run = text: genInspect.evalQuery (genInspect.parseSql text);
  names = rows: map (r: r.name) rows;

  # `a` and `b` carry every column. `n` carries none of them (a MISSING attribute), and `z` carries
  # each as an explicit `null`. `alt` is null on the other side of the pair: present on `a` and `n`,
  # absent from `b` and `z`, so `zone` against `alt` puts a null on the left (n), on the right (b)
  # and on both (z).
  tables = {
    bell = {
      a = {
        zone = "a";
        weight = 3;
        alt = "a";
      };
      b = {
        zone = "b";
        weight = 7;
      };
      n = {
        alt = "q";
      };
      z = {
        zone = null;
        weight = null;
      };
    };
    # `r1` joins `a`; `r2` has no `zone` and `r3` an explicit null one, so each would join `n` and
    # `z` if a null key matched a null key.
    rope = {
      r1 = {
        zone = "a";
        tag = "t1";
      };
      r2 = {
        tag = "t2";
      };
      r3 = {
        zone = null;
        tag = "t3";
      };
    };
    # THE NULL-FREE CONTROL: every row carries every column it is compared on.
    peal = {
      p1 = {
        zone = "a";
        weight = 1;
      };
      p2 = {
        zone = "b";
        weight = 2;
      };
    };
  };
  q = text: names (run text tables);

  # THE GATE'S SUBJECT: a real inspector over a register where one bell carries `zone` and the
  # rest do not, plus `gong-3`, whose `zone = "b"` makes the inequality's answer non-empty.
  zoned =
    let
      register = {
        carillon = {
          cymbal-1.voice = "bright";
          cymbal-2.voice = "bright";
          gong-1 = {
            voice = "deep";
            zone = "a";
          };
          gong-2.voice = "deep";
          gong-3 = {
            voice = "deep";
            zone = "b";
          };
        };
        tower = {
          north = { };
          south = { };
        };
      };
      relations = {
        hangsIn = {
          cymbal-1 = [ "north" ];
          gong-1 = [ "north" ];
          cymbal-2 = [ "south" ];
          gong-2 = [ "south" ];
        };
      };
      fact = label: src: dst: {
        head = "${label}:${src}:${dst}";
        relata = [
          src
          dst
        ];
      };
      declarations = [
        (fact "hangsIn" "cymbal-1" "north")
        (fact "hangsIn" "gong-1" "north")
        (fact "hangsIn" "cymbal-2" "south")
        (fact "hangsIn" "gong-2" "south")
      ];
      program = genProgram.program (
        builtins.attrNames register.carillon ++ builtins.attrNames register.tower
      ) declarations;
      model = genProgram.model {
        inherit program;
        interpretation = [ ];
        prior = null;
        complete = true;
      };
    in
    genInspect.mkInspector {
      inherit
        register
        relations
        declarations
        model
        ;
      minted = {
        nodes = { };
        edges = [ ];
      };
    };
in
{
  flake.tests.nulls = {
    # ── A MISSING ATTRIBUTE READS AS NULL ──
    test-a-missing-attribute-reads-as-null = {
      expr = run "SELECT name, zone FROM bell" tables;
      expected = [
        {
          name = "a";
          zone = "a";
        }
        {
          name = "b";
          zone = "b";
        }
        {
          name = "n";
          zone = null;
        }
        {
          name = "z";
          zone = null;
        }
      ];
    };

    # ── A COMPARISON WITH NULL IS NEVER TRUE: each operator, `=` and `!=` both ──
    # `weight = weight` is the sharp `=` case: null = null is not true either.
    test-equality-with-null-is-never-true = {
      expr = {
        literal = q "SELECT name FROM bell WHERE zone = 'a'";
        self = q "SELECT name FROM bell WHERE weight = weight";
        columns = q "SELECT name FROM bell WHERE zone = alt";
      };
      expected = {
        literal = [ "a" ];
        self = [
          "a"
          "b"
        ];
        columns = [ "a" ];
      };
    };

    # The defect this unit removes: `zone != 'a'` kept `n` and `z`.
    test-inequality-with-null-is-never-true = {
      expr = {
        literal = q "SELECT name FROM bell WHERE zone != 'a'";
        number = q "SELECT name FROM bell WHERE weight != 3";
        self = q "SELECT name FROM bell WHERE weight != weight";
        columns = q "SELECT name FROM bell WHERE zone != alt";
      };
      expected = {
        literal = [ "b" ];
        number = [ "b" ];
        self = [ ];
        columns = [ ];
      };
    };

    # The defect this unit removes: each of these aborted with "cannot compare … with null".
    test-ordering-with-null-is-never-true-and-does-not-abort = {
      expr = {
        lt = q "SELECT name FROM bell WHERE weight < 5";
        le = q "SELECT name FROM bell WHERE weight <= 7";
        gt = q "SELECT name FROM bell WHERE weight > 3";
        ge = q "SELECT name FROM bell WHERE weight >= 3";
        string = q "SELECT name FROM bell WHERE zone > 'a'";
        nullLeft = q "SELECT name FROM bell WHERE alt > zone";
        nullRight = q "SELECT name FROM bell WHERE zone < alt";
        bothSelf = q "SELECT name FROM bell WHERE weight >= weight";
      };
      expected = {
        lt = [ "a" ];
        le = [
          "a"
          "b"
        ];
        gt = [ "b" ];
        ge = [
          "a"
          "b"
        ];
        string = [ "b" ];
        nullLeft = [ ];
        nullRight = [ ];
        bothSelf = [
          "a"
          "b"
        ];
      };
    };

    # LIKE and IN already never held on a null operand; pinned beside the rest.
    test-like-and-in-with-null-are-never-true = {
      expr = {
        like = q "SELECT name FROM bell WHERE zone LIKE '%'";
        inList = q "SELECT name FROM bell WHERE zone IN ('a', 'b')";
      };
      expected = {
        like = [
          "a"
          "b"
        ];
        inList = [
          "a"
          "b"
        ];
      };
    };

    # The quoted text is a value like any other; the bare word is refused by the parser
    # (`ci/tests-error.nix`), which a caller can catch.
    test-the-text-null-in-a-list-is-a-text = {
      expr = {
        quoted = names (run "SELECT name FROM reel WHERE zone IN ('NULL')" { reel.r.zone = "NULL"; });
        bare = map (text: (builtins.tryEval (builtins.deepSeq (genInspect.parseSql text) null)).success) [
          "SELECT name FROM bell WHERE zone IN (NULL)"
          "SELECT name FROM bell WHERE zone IN (NULL, null)"
          "SELECT name FROM bell WHERE zone NOT IN ('a', NULL)"
          "SELECT name FROM bell WHERE zone = NULL"
          "SELECT name FROM bell WHERE zone LIKE NULL"
          "SELECT name FROM bell WHERE zone LIKE 5"
          "SELECT name FROM bell WHERE zone LIKE true"
          "SELECT name FROM bell WHERE zone LIKE FALSE"
        ];
      };
      expected = {
        quoted = [ "r" ];
        bare = [
          false
          false
          false
          false
          false
          false
          false
          false
        ];
      };
    };

    # Beside a value a bare NULL matches nothing: not the text 'NULL', not a null or missing value, not a
    # list that holds a null.
    test-null-beside-a-value-in-a-list-matches-nothing = {
      expr =
        let
          reel = {
            a.zone = "a";
            text.zone = "NULL";
            null.zone = null;
            missing = { };
            list.zone = [
              null
              "x"
            ];
          };
          q' = where: names (run "SELECT name FROM reel WHERE ${where}" { inherit reel; });
        in
        {
          after = q' "zone IN ('a', NULL)";
          before = q' "zone IN (NULL, 'a')";
          several = q' "zone IN (NULL, 'a', null)";
          alone = q' "zone IN ('a')";
        };
      expected = {
        after = [ "a" ];
        before = [ "a" ];
        several = [ "a" ];
        alone = [ "a" ];
      };
    };

    # An unquoted word after LIKE is still read as a text.
    test-control-an-unquoted-like-pattern-is-served = {
      expr = names (
        run "SELECT name FROM reel WHERE zone LIKE abc" {
          reel = {
            r.zone = "abc";
            s.zone = "b";
          };
        }
      );
      expected = [ "r" ];
    };

    # `TRUE` in a list is the boolean, as it is after `=`; the quoted `'TRUE'` is a text.
    test-a-boolean-in-a-list-is-the-boolean = {
      expr =
        let
          reel = {
            lit.flag = true;
            dark.flag = false;
            text.flag = "TRUE";
          };
          g = where: names (run "SELECT name FROM reel WHERE ${where}" { inherit reel; });
        in
        {
          yes = g "flag IN (TRUE)";
          no = g "flag IN (FALSE)";
          either = g "flag IN (TRUE, false)";
          quoted = g "flag IN ('TRUE')";
          equals = g "flag = TRUE";
        };
      expected = {
        yes = [ "lit" ];
        no = [ "dark" ];
        either = [
          "dark"
          "lit"
        ];
        quoted = [ "text" ];
        equals = [ "lit" ];
      };
    };

    # ── AN ORDERING NEEDS TWO VALUES THAT HAVE ONE ──
    # Every pair without an order is refused where a caller can catch it (`false`), under each
    # operator; the message is pinned in `ci/tests-error.nix`. Before, each aborted the evaluation.
    test-an-ordering-without-an-order-is-catchable = {
      expr =
        let
          caught =
            row: where:
            (builtins.tryEval (
              builtins.deepSeq (run "SELECT name FROM reel WHERE ${where}" { reel.r = row; }) null
            )).success;
        in
        {
          operators = map (op: caught { size = 3; } "size ${op} 'a'") [
            "<"
            "<="
            ">"
            ">="
          ];
          columns = caught {
            size = 3;
            zone = "a";
          } "zone < size";
          boolean = caught { lit = true; } "lit > FALSE";
          set = caught { lamp.oil = 1; } "lamp > 1";
          list = caught {
            low = [
              1
              "a"
            ];
            high = [
              1
              2
            ];
          } "low < high";
          listAgainstText = caught { low = [ 1 ]; } "low < 'a'";
        };
      expected = {
        operators = [
          false
          false
          false
          false
        ];
        columns = false;
        boolean = false;
        set = false;
        list = false;
        listAgainstText = false;
      };
    };

    # The control: every pair Nix orders keeps its answer, and equality across kinds is not an ordering.
    test-control-an-ordering-with-an-order-is-served = {
      expr =
        let
          holds = row: where: run "SELECT name FROM reel WHERE ${where}" { reel.r = row; } != [ ];
          lists = {
            short = [ 1 ];
            long = [
              1
              "a"
            ];
            high = [
              2
              "a"
            ];
          };
        in
        {
          float = holds { size = 2.5; } "size > 2";
          text = holds { zone = "b"; } "zone > 'a'";
          prefix = holds lists "short < long";
          firstItemDecides = holds lists "long < high";
          same = holds lists "long <= long";
          equal = holds { size = 3; } "size = 'a'";
          unequal = holds { size = 3; } "size != 'a'";
          skipped = holds { size = 3; } "size = 3 OR size < 'a'";
        };
      expected = {
        float = true;
        text = true;
        prefix = true;
        firstItemDecides = true;
        same = true;
        equal = false;
        unequal = true;
        skipped = true;
      };
    };

    # ── NULLS NEVER JOIN ──
    # Before: `n` and `z` each joined `r2` and `r3`, four rows from null = null.
    test-null-keys-never-join = {
      expr = run "SELECT b.name, r.tag FROM bell b JOIN rope r ON r.zone = b.zone" tables;
      expected = [
        {
          name = "a";
          tag = "t1";
        }
      ];
    };

    # A LEFT JOIN keeps a null-keyed row once, padded, because nothing matches it.
    test-a-null-key-left-joins-nothing-and-is-padded = {
      expr = run "SELECT b.name, r.tag FROM bell b LEFT JOIN rope r ON r.zone = b.zone" tables;
      expected = [
        {
          name = "a";
          tag = "t1";
        }
        {
          name = "b";
          tag = null;
        }
        {
          name = "n";
          tag = null;
        }
        {
          name = "z";
          tag = null;
        }
      ];
    };

    # ── IS NULL / IS NOT NULL SELECT THOSE ROWS ──
    # Missing and explicit null alike; a LEFT JOIN's padded column is null too.
    test-is-null-and-is-not-null-select-the-null-rows = {
      expr = {
        isNull = q "SELECT name FROM bell WHERE zone IS NULL";
        isNotNull = q "SELECT name FROM bell WHERE zone IS NOT NULL";
        padded = q "SELECT b.name FROM bell b LEFT JOIN rope r ON r.zone = b.zone WHERE r.tag IS NULL";
      };
      expected = {
        isNull = [
          "n"
          "z"
        ];
        isNotNull = [
          "a"
          "b"
        ];
        padded = [
          "b"
          "n"
          "z"
        ];
      };
    };

    # ── THE COMBINATORS ──
    # `zone = 'a' OR zone != 'a'` is not every row: on a null row both disjuncts are UNKNOWN.
    test-and-or-over-a-null-comparison-keep-only-true-rows = {
      expr = {
        excludedMiddle = q "SELECT name FROM bell WHERE zone = 'a' OR zone != 'a'";
        conjunction = q "SELECT name FROM bell WHERE zone != 'a' AND weight > 0";
        withIsNull = q "SELECT name FROM bell WHERE zone != 'a' OR zone IS NULL";
      };
      expected = {
        excludedMiddle = [
          "a"
          "b"
        ];
        conjunction = [ "b" ];
        withIsNull = [
          "b"
          "n"
          "z"
        ];
      };
    };

    # ── THE CONTROL: on a null-free table every operator answers as it always did ──
    test-control-every-operator-on-a-null-free-table = {
      expr = {
        eq = q "SELECT name FROM peal WHERE zone = 'a'";
        ne = q "SELECT name FROM peal WHERE zone != 'a'";
        lt = q "SELECT name FROM peal WHERE weight < 2";
        le = q "SELECT name FROM peal WHERE weight <= 2";
        gt = q "SELECT name FROM peal WHERE weight > 1";
        ge = q "SELECT name FROM peal WHERE weight >= 1";
        join = run "SELECT p.name, r.tag FROM peal p JOIN rope r ON r.zone = p.zone" tables;
      };
      expected = {
        eq = [ "p1" ];
        ne = [ "p2" ];
        lt = [ "p1" ];
        le = [
          "p1"
          "p2"
        ];
        gt = [ "p2" ];
        ge = [
          "p1"
          "p2"
        ];
        join = [
          {
            name = "p1";
            tag = "t1";
          }
        ];
      };
    };

    # ── THROUGH A REAL INSPECTOR: the gate's subject, both entries ──
    test-the-display-entry-reads-null-by-the-rule = {
      expr = {
        ne = names (zoned.show "SELECT name FROM carillon WHERE zone != 'a'");
        gt = names (zoned.show "SELECT name FROM carillon WHERE zone > 'a'");
        isNull = names (zoned.show "SELECT name FROM carillon WHERE zone IS NULL");
      };
      expected = {
        ne = [ "gong-3" ];
        gt = [ "gong-3" ];
        isNull = [
          "cymbal-1"
          "cymbal-2"
          "gong-2"
        ];
      };
    };

    test-the-witness-entry-reads-null-by-the-rule = {
      expr = map (r: removeAttrs r [ "witness" ]) (
        zoned.query "SELECT name FROM carillon WHERE zone != 'a'"
      );
      expected = [ { name = "gong-3"; } ];
    };
  };
}
