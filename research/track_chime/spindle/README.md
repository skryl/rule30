# An unbounded wait for a five-zero halt prediction

Watch **site 73 at every tick**. On this infinite family of nonerasing
eight-rule inputs the first five consecutive zeros signal eventual
entry into the terminal cycle. Some waits exceed any prescribed bound.
Their paired nonterminal inputs keep the exact 137-tick oscillator
forever. No date, distance, input length or moving head enters the test.

The sender is already in the initial input. [Lean proves](../../../Rule30/TrackChimeSpindleTiming.lean)
that even the last zero of the first report precedes the first scheduled
command read. The signal predicts the outcome on this restricted family.
A generated halt packet on general inputs remains open, as does universality.

## One fixed table and two fixed backgrounds

Take the [eight-rule Latch](../../double_relay_bobbin_track/latch/README.md) with
payload `01001`, the same table as [Vane](../vane/README.md).
For each m ≥ 0 let h = 13 + 612m and S = 2ʰ.

* The literal input w has length 55S. It begins at 604.
* The usual [Uniform](../../track/uniform/README.md) row from site 599 consists
  of `10001`, then w, the table header, a final one and the blank
  eastern background. The same 137-periodic plate fills all sites
  west of the header.
* Write M = 603 + 46S. Every cell before M follows that same plate.
  At M put the 32 bits of `0xaa9c7f28 + 2b`, least significant first.
  All remaining input digits are zero. By [construction](../../../Rule30/TrackChimeSpindleLayout.lean),
  M is a multiple of 19 and of 137.

The [two full rows](../../../Rule30/TrackChimeSpindlePlate.lean) for a given m
differ only at M + 1, input digit 46S. There is no second copy of b.
From the left through any fixed site, both rows eventually agree with
the same periodic background as m increases.

## What happens on the orbit

The two low bits of the initial word at M are `0b`. They choose the
direction of a [Steer marker](../../quick_library/steer/README.md).

| Literal digit | Travel | At site 73 | Eight-rule outcome |
| --- | --- | --- | --- |
| 0 | West 19 sites per 65 ticks | Five zeros after an unbounded wait | Terminal cycle |
| 1 | East one site per 11 ticks | Undisturbed oscillator forever | Nonterminal fixed sweep |

The westbound marker reaches site 95 after D = 65(M/19 − 5) ticks.
The [alarm proof](../../../Rule30/TrackChimeSpindleAlarm.lean) keeps the
oscillator undisturbed through the approach. By the
[Welcome calculation](../../watch_head_canal/welcome/README.md), the first five-zero
window starts at D + 43 and completes at D + 47.
For m = 0, M = 377,435, and the first report completes at tick 1,290,947.

## Why the table agrees

The first h sweeps halve the input repeatedly. The [selection proof](../../../Rule30/TrackChimeSpindlePick.lean)
gets the exact 55-digit result after 2,200(S − 1) raw commands.
Only digit 46 differs. On zero, 16 more sweeps suffice for the terminal
singleton. On one, 11 more sweeps reach `0001001000` in phase one,
where the machine stays. The [simulation proof](../../../Rule30/TrackChimeSpindleLive.lean)
also excludes all earlier terminal events on the nonterminal branch.

There is a separate [moving clock](../../../Rule30/TrackChimeSpindleClock.lean)
on the very same row. The periodic background changes on moving rays
at every required power-of-two interval. The [external reader](../../../Rule30/TrackChimeSpindleRead.lean)
finds increasingly late, increasingly eastern physical cells equal to
the eight-rule command heads. Three highs ten commands apart occur iff
site 73 sees five zeros. The earlier stationary report and later moving
samples both depend on the initial input.

## Reproduce

```sh
lake build Rule30.TrackChimeSpindleTiming
make orbit_fast
python -m research track_chime_spindle --full
SPINDLE_FULL=1 python -m unittest discover -s tests -p test_track_chime_spindle.py
```

The raw replay scans both 450,560-digit inputs at m = 0 through the
first possible completion. The larger inputs use exact random access
to the selected digits. Lean verifies all m and the infinite quiet trace.
