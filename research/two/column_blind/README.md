# A finite stationary simulation through five labels

Every two-counter program with at most five labels, including HALT,
has an effective finite input for the [stationary detector](../column_machine/README.md).
The construction takes a table, an entry and two natural operands.
It needs no supplied time horizon. This is a decidable size class.
The argument does not settle universality for larger machines.

## Why a late first halt needs six labels

Write M for the number of labels and take B positive with both operands
strictly below B. Call X blind if each decrement of X has identical exits
or at least one exit directly to HALT. While Y stays positive, the next
running label is determined by the current label. An X test can still
terminate the run.

* If the run returns to a label with Y strictly larger after staying
  positive, Y cannot subsequently reach zero at a running label. To
  bound the prefix before any running zero, take the last visits to the
  attained Y levels on an ascent. Their labels must be distinct.
* Consequently Y stays below D = B + M up to the last running Y zero.
  The height bound on the other counter gives X below A = B + M D.
  There are at most M A D distinct configurations in this box. A
  first-halt path cannot repeat a configuration.
* In the remaining positive segment we can force every Y test to take
  the positive exit. The one-counter estimate bounds the remaining
  time by M (A + M + 1), including the boundary step.

The same argument works with the axes exchanged. Beyond the resulting
cutoff, both registers would therefore need a decrement with two distinct
running exits. Both also need an increment with a running successor by
the one-counter height argument. These four labels are distinct. The
instruction entering HALT and HALT itself require two further labels.

[The Lean construction](../../../Rule30/TwoColumnBlindInput.lean) uses the
sufficient bound h < 5 (6 B + 25) (B + 5) + 5 (6 B + 31) on first
halting time h. This bound need not be sharp. The compiler enumerates
the same candidate paths for all programs of a fixed size and entry
with the declared capacity. It rejects closed sets of running exits and
impossible repetitions before producing the per-program trials.

## Replay

```sh
make orbit_fast
python3 -m unittest tests.python.two.test_two_column_five tests.python.general.test_orbit_west
python3 -m research two_column_five 1 1
```

The example takes 17 source steps. With B = 2 the schedule has 1,510
stages, 2,575,339 Rule 30 ticks and 10,301,357 installed sites. A direct
orbit scan finds the first hit at tick 2,555,307. The fixed word at
sites −10 through 0 is checked every tick. The proof covers the
infinite tail after the scan as well.
