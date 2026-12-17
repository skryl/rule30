# A regenerated switch controls its own next read

Two initial Rule 30 rows differ only at site zero, which holds a bit b.
Their western tails have the same period and their eastern tails are
both zero. On each ordinary, unedited orbit let

~~~text
T = 88n       J = −63n       e = b XOR (n mod 2).
~~~

At tick T, site J holds e. Ten ticks later, the row contains a full
[Turn command](../turn/README.md). Its two keep sites J−6 and J−5
hold e and its complement. The separate data site J−4 holds one.
The flip switch is on. At tick T + 88, site J−63 holds the result
of applying NAND to the keep and data sites. This result writes the
keep sites of the next command. The reads alternate between enabled
and masked indefinitely.

There is an all-round test of whether those keep sites are functional.
In a separate run, clear just site J−4 at tick T + 10. Compare any
later round n + 1 + m with the original run. Its generated keep
switch differs **if and only if** the generated keep switch in round n
was on. This holds for every m and n, with no later edits.
[Live.cells, propagated and effect](../../../Rule30/HiddenTileLiveCycle.lean)
prove these statements, including the coordinates of the affected
switches. The unedited construction uses no external input after time zero.

## Installation and scope

* A [151-site packet](../../../Rule30/HiddenTileLive.lean) lies immediately
  west of the input e. Choose a datum d and a flip bit f. All eight
  cases have the same low pair sequence during the ten ticks before
  the command appears. The eastern suffix beyond e is arbitrary.
* [Live.Ready.command](../../../Rule30/HiddenTileLiveWrite.lean) proves the
  full 137-site command and its independent datum d are present.
  The next bit is (e AND d) XOR f. The whole western continuation
  at that next contact can be chosen independently of e and of
  diagnostic changes to d.
* [Live.material](../../../Rule30/HiddenTileLiveLimit.lean) constructs
  initial data by successive finite inverse steps. A prefix of n
  packets fixes the 151n sites immediately west of zero.
  [Live.control](../../../Rule30/HiddenTileLiveMove.lean) gives the switch
  sites for an arbitrary prescribed sequence of d and f.
* [Live.code](../../../Rule30/HiddenTileLivePeriod.lean) proves that any
  ultimately periodic program has an encoding with periodic exterior
  tails. The displayed circuit uses d = f = 1 throughout. Its
  western period bound of 2^176 is a worst-case finite-state bound.
  No large period table is needed for a finite experiment.

## Replay

~~~sh
python3 -m research hidden_tile_live 12 --clear 3
python3 -m research hidden_tile_live 12 --clear 2
python3 -m research hidden_tile_live 12 --bit 1
~~~

[Live.preview](../../../Rule30/HiddenTileLivePreview.lean) proves the crop
from −151m through zero suffices for m rounds, including the
single-site diagnostic. The script samples the ordinary rule and
checks the full generator and received commands in both runs.
The intervention is specified as a tick and a site.

This circuit carries one bit along a moving path. The infinite
statement concerns the generated switches there. It does not supply
an unbounded queue or a stationary halting test.
