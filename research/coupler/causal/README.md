# From a visible marker to a causal input

The [four-cell marker](../window/README.md) `111??0` gives two ticks of
warning. Sometimes changing the low bit cannot prevent the report.
Exactly one eight-cell word distinguishes the other case.

## The decisive word

Number the Canal station 0 and assume its clock is intact. The usual
phase-11 startup with `01101` at 1 through 5 qualifies. Another
sufficient preparation is any initial Canal phase followed by at least
16 quiet ticks. Both preparations preserve the five-bit bound used
in the [proof](../../../Rule30/CouplerWindowMarker.lean) while waiting.

| Sites −2 through 5 | Effect during the next two ticks |
| --- | --- |
| `11110011` | The low at 3 decides the report. Raising it suppresses this report. |
| `111010??` | A high at 2 commits the report. Nothing from 3 onward can now stop it. |

Question marks denote unrestricted cells. These are the only two
possibilities at the first marker under that bound. The next 01 at
the station is two ticks later. The leftmost three highs identify
phase 9 using only the cells themselves.

On a quiet waiting orbit, any phase-9 tick admits a diagnostic change
on a separate copy. Site 3 is high. Replacing the suffix from 3
onward causes a report in two ticks exactly when that replacement
starts with a low. No alignment clock is needed to observe the first
01. The change tests how a release would work. It is external to
the ordinary orbit.

### Same arrival date, different causes

On two zero-tailed rows the first marker is at tick 37 and the first
01 is at tick 39. One input word starts at site 1, low bit first.

| Initial word | First qualified low at 4 | Change site 3 to high at tick 37 |
| --- | ---: | --- |
| `0xf316` | 36 | No report ever |
| `0x1316` | 30 | Still reports at 39 |

The first result follows from a permanent lock reached 24 ticks after
the comparison change. In the second case every replacement from
site 3 onward retains the original report. The earlier [fourth-site
test](../wake/README.md) supplies a different causal intervention at
tick 30 on that row.

[WindowSwitch](../../../Rule30/CouplerWindowSwitch.lean) proves the input
rule. [WindowIntervention](../../../Rule30/CouplerWindowIntervention.lean)
checks both examples. [WindowCausal](../../../Rule30/CouplerWindowCausal.lean)
derives the exact word and proves that changing one cell suffices
whenever any replacement of that suffix can suppress the report.

## Can the raw Queue supply this low?

The [Copper signal](../../../Rule30/CopperActual.lean) has a westbound zero
during its passage through a clear interval of the moving Queue.
That particular zero cannot simply serve as the decisive low above.

* At a waiting station the four cells 2 through 5 must contain a one.
  [Window.misses](../../../Rule30/CouplerWindowStrip.lean) places the
  station relative to a genuine Copper clearance. If its third or
  fourth input were at the travelling low during the stated flight,
  the four cells would already have been blank at clearance time.
* Even for a receiver prepared later, a causal third-site low needs
  highs at 4 and 5. The fifth site is still forced low while its
  backward light cone lies inside the clear interval.
  [Window.uncollided](../../../Rule30/CouplerWindowCausal.lean) gives the exact
  range. This conclusion also covers the first collision tick when
  the indicated distance bounds hold.
* [WindowGap](../../../Rule30/CouplerWindowGap.lean) separately excludes a
  visible marker with site 3 followed by four more zeros after 16
  quiet ticks. The proof checks the possible predecessors against
  the clock history.

These bounds concern direct placement of that travelling bit.
After interaction with the data at the far side of the clear interval,
a later transformation could still supply the required word. No
general construction of that transformation is known here.

## Projecting possible clock histories

[The projection tool](coupler_projection.py) starts with an empty
window and extends it one eastern cell at a time. At each width it
admits both extensions of the previous set, then iterates 13-tick
cycles until the set stops shrinking. Every actual history of
arbitrarily long quiet duration projects into the surviving set.
Fresh unknown bits can admit extra possibilities. A surviving word
still needs an ordinary Rule 30 realization.

For the first 01 in phase 11 the distinct projected 12-bit words
number 136, 63 and 29 at retained widths 12, 16 and 20. These are
finite graph computations. The gap proof has its own Lean certificate.

```sh
lake build Rule30.CouplerWindowCausal Rule30.CouplerWindowGap
python3 -m research coupler_projection --width 20
python3 -m unittest discover -s tests -p 'test_coupler*.py'
```
