# A five-state alarm that can fire again

One fixed detector on sites **−6568 through −1** of ordinary Rule 30
reports at any selected instruction entered in state 0. The new state
can be *any* function of the old one, including a constant. The alarm
checks every tick. For an infinite program its complete set of hits is

    { 19698 i | instruction i enables the test and its incoming state is 0 }.

[Theorem report](../../../Rule30/DoubleTapePentWatchProgram.lean) holds for
all five initial states. All theorem names below are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch`.

## Applying it to two counters

Use the [Barrington stages](../circuit/README.md) for all
finite two-counter tables. The same enable sequence works for every
table size, table, starting label and pair of natural counters.
`machine p s true` tests for stopping. Changing just site −2 in
the initial row requests the complementary stream of answers.

* [events and exact_time](../../../Rule30/DoubleTapePentWatchFlow.lean) identify
  **all** matches with the requested answers. At stage d the only
  possible date is 19698 times the number of literals through d.
  This is at most 19698 × (6 + (d+1)² + 2(d+1)).
* [eventually](../../../Rule30/DoubleTapePentWatchFlow.lean) gives a match
  somewhere exactly if the given two-counter run halts.
  [unbounded](../../../Rule30/DoubleTapePentWatchPin.lean) strengthens this
  to matches at arbitrarily late times. No timing input is needed
  to recognize a match.
* Each literal i is read at site −249 at tick 19698i + 13665.
  [driven and issues](../../../Rule30/DoubleTapePentWatchDrive.lean) prove
  that writing **only** this pin on a common board gives exactly
  the autonomous report stream for those bits. Other sites at
  that tick retain their ordinary values. The board includes the
  common enable schedule. Supplying the pins is external input.

The general autonomous construction needs a western stream of
queries extending arbitrarily far. No finite installer for those
unbounded queries has been proved. For an ultimately periodic
instruction sequence, [compiled](../../../Rule30/DoubleTapePentWatchRepeat.lean)
does give one finite encoding with common exteriors. In particular
`hits` gives a finite installation reporting every 19698 ticks at
initial state zero and staying silent forever at the other states.
The period bound is exponential, and the Python checks below use
only the required light cone.

## How to separate the reports

Each instruction uses three 6566-tick passes of the
[five-state station](../overview/README.md).

1. At entry the pass advances q to q+1 modulo five if enabled and
   preserves q otherwise. The detector word contains exactly the
   advancing pass and the two cells of state zero.
2. Undo the first pass, apply the desired map, and adjust its output
   by the transposition (1 2) if this composite sends 0 to 1.
3. Apply the same adjustment. Its square is the identity.

The last two passes cannot send 0 to 1. Even a different tape with
the same effect on some other state cannot cause a false report,
because the detector forces that transition on zero. In a literal
instruction the second pass only undoes the first. The third is a
five-command query padded with five rotations that act as the
identity. [command_action and ask_action](../../../Rule30/DoubleTapePentWatchGuard.lean)
prove the two constructions.

Each possible hit imposes [a stock region and a moving marker](../../../Rule30/DoubleTapePentWatch.lean)
1118 ticks later. In overlapping regions the period-101 stock
forces the difference of launch dates to be divisible by 101.
The moving marker excludes differences from 404 through 4166.
For 101, 202 and 303 a [twelve-site comparison](../../../Rule30/DoubleTapePentWatchGap.lean)
in the common initial strip is contradictory. Every interior tick
is within this exclusion distance of a neighboring launch.
[Site.aligned](../../../Rule30/DoubleTapePentWatchRead.lean) therefore
excludes every interior match.

For a replaced query bit, the first 533 ticks of its pass still
come from the original orbit. A valid [new start at the pin](../../../Rule30/DoubleTapePentWatchEdit.lean)
has its own marker 585 ticks later. Any early competing burst is
separated by at least 533 ticks. [Input.quiet](../../../Rule30/DoubleTapePentWatchGapEdit.lean)
excludes those bursts as well as late matches. This proves the
same all-tick result after arbitrarily many pin interventions.

## Try a one-cell edit

```sh
lake build Rule30.DoubleTapePentWatchDrive
make preload_fast orbit_fast
python3 -m research double_tape_pent_watch
python3 -m unittest discover -s tests -p test_double_tape_pent_watch.py
```

Start at zero, ask a low query and then repeat the identity with
the alarm enabled. The first three openings give just one match
at tick 0. Toggle site −249 at tick 13665. The detector now fires
at ticks 0, 19698 and 39396. The script compares all 6568 sites at
each of the 39397 ticks in each run. The tests independently decode
the command packets for all 3125 maps with both choices of enable.
