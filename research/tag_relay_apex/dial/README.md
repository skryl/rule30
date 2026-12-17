# A four-bit label from two readings at one site

Use the [stationary Apex return](../overview/README.md) with five extra
spins on every turn. At **site −884**, compare two readings **17,122
ticks apart**. Slide the comparison along every ordinary tick, starting
at zero. The first **1 followed by 0** reveals the initial four-bit
label. Only the two readings matter for each comparison.

| Initial phase | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Turns until 5 | 15 | 10 | 2 | 7 | 3 | 0 | 9 | 14 | 13 | 11 | 5 | 6 | 12 | 8 | 4 | 1 |

For a table entry r, the starts are exactly

    2115 + 17122 r + 273952 q,   q = 0, 1, 2, …

For example, phase 0 gives its first match at tick 258,945.
The opposite transition occurs one turn earlier. Every other comparison
agrees. The entire vertical column has **least period 273,952**, even
after discarding any finite number of initial readings. A single
comparison gives a yes or no answer. The date of the first match carries
the four bits.

## Proof

The [open-lane marker](../beat/README.md) adds a high on phase 5.
With a receiver, the background later in a turn can depend on the
remaining program. [Shade](../../../Rule30/TagRelayApexShade.lean) compares two
inputs with that same program. It follows the known west edge through
the lane and the synchronized receiver. [Mirror](../../../Rule30/TagRelayApexMirror.lean)
extends equality through any certified 260-tick landing, every
additional spin and even a final landing displaced to the east. The
only possible discrepancy is the tick-2115 high.

[Echo](../../../Rule30/TagRelayApexEcho.lean) handles every tick of an infinite
sequence of such commands. [Lag](../../../Rule30/TagRelayApexLag.lean) compares
a run with its own future after one repeating program block. A
disagreement identifies a phase-5 visit on exactly one of those two
turns. The [five-spin permutation](../../../Rule30/TagRelayApexDial.lean) cycles
through all sixteen labels, so a downward discrepancy identifies phase
5 on the earlier turn. Every period of the column must preserve this
arithmetic progression of starts.

[Period](../../../Rule30/TagRelayApexPeriod.lean) proves existence of one pair
of periodic exteriors for all inputs of any fixed repeating command
sequence. Its bound on western period plus preperiod is exponential.
The replay constructs just the needed finite prefix, including 884
extra western cells to cover the final light cone. No state is replaced
between turns. This demonstration reads a finite register. A changing,
unbounded tag queue still needs a physical interface to that register.

## Replay

```sh
make orbit_fast preload_fast
python -m research tag_relay_apex_dial 0 --turns 17 --right 110101
APEX_DIAL_FULL=1 python -m unittest tests.python.tag_relay_apex.test_tag_relay_apex_dial
lake build Rule30.TagRelayApexDial
```

The extended test checks all 273,952 consecutive comparison starts for
each of the 16 phases, with no assumed timing filter.
