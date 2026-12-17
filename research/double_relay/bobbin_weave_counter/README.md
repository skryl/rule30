# Two counters on an expanding array

[Counter.compact_correct](../../../Rule30/DoubleRelayBobbinWeaveCounterCompact.lean)
reduces halting of any [two-counter program](../../../Rule30/TwoMachine.lean) to
exhaustion of one [array controller](../../../Rule30/DoubleRelayBobbinTrackTypes.lean).
Its table depends only on the program. The starting word depends only on
the initial configuration. Every nonempty word reached, including words
partway through an instruction, satisfies the controller's requirements.

This is a source-level simulation. The times and lengths here count
controller passes and array cells. Compiling a pass into [binary sweeps
and cyclic tags](../bobbin_weave/README.md) has additional costs.
No Rule 30 orbit is assumed in the proof.

## The two marks

At level k the array has N = 2^(k+1) cells. Each cell holds the same
instruction label and one of five phases. Six individual bits mark X, Y,
the first cell, the midpoint, activity and the current digit. Two more
bits store a comparison state. The [full alphabet](../../../Rule30/DoubleRelayBobbinWeaveCounterAlphabet.lean)
therefore has 5 × 256 = 1280 symbols per instruction label.

Counter value x is represented by marking the cell at the reversal of
its k+1 binary digits, with leading zeros included. X and Y can occupy
the same cell. For example, at width 16 the value 13 = 1101 marks
position 11 = 1011, counting from zero. The initial `compact` word uses
the smallest fitting level. Its length is at most 2 max(1,x,y).
`read_compact` and `decode_config` prove that the two positions and the
width recover both numbers and the common label.

## One instruction

The [finite table](../../../Rule30/DoubleRelayBobbinWeaveCounterProgram.lean)
consults one old cell and one signal bit per pass. Neither the level
nor a digit index is stored. Each nonhalting instruction begins with
two passes.

1. **Start.** Write each old cell followed by a fresh unmarked cell.
   Position i becomes 2i. This preserves the represented numbers
   because increasing the reversal width by one appends a low zero.
   It also preserves the first and midpoint marks. There is now room
   to increment either counter.
2. **Check.** Broadcast whether the selected counter is marked at the
   first cell. A decrement at zero takes its zero exit immediately,
   retaining both marks. Otherwise begin comparing all possible
   successor positions with the selected mark.

The following three passes repeat until the final digit.

| Phase | Signal | Local effect |
| --- | --- | --- |
| Split | Inclusive prefix XOR of active flags | Save its complement as the current digit. Keep active cells whose signal is true. |
| Feed | Digit at the selected counter mark | Update the two-bit comparison state against the local digit. |
| Finish | Digit at the midpoint | If false, repeat. If true, install the selected counter's new mark, retain the other mark, change label and reset the comparison. |

Initially all cells are active. At split d the active positions are
exactly the multiples of 2^d. There are an even number of them. The
inclusive XOR is true at the first active position and toggles at each
successive active position. Its complement is therefore bit d of
every index. Restricting active positions to those with a true signal
retains the multiples of 2^(d+1). The midpoint has just one set bit,
so its signal ends the loop after precisely k+2 digits. Every broadcast
uses a unique possible sender.

The digits of a position, read low to high, give the represented number
from most significant to least significant. Let E mean equal prefixes
and S mean the second prefix is the first plus one. Start with E true
and S false. Reading digits a and b gives

    E' = E and a = b
    S' = (E and a = 0 and b = 1) or (S and a = 1 and b = 0)

For an increment, a is the broadcast digit and b is local. For a
decrement they exchange roles. By the [digit proof](../../../Rule30/DoubleRelayBobbinWeaveIndex.lean)
the single accepting position is exactly the desired successor or
predecessor. A decrement at zero already exited before the loop.

## Timing and checks

[`instruction`](../../../Rule30/DoubleRelayBobbinWeaveCounter.lean) proves the
next encoded configuration is reached after two passes for a zero exit
and 2 + 3(k+2) for any other nonhalting instruction. `successor` reads
it back. A halt instruction empties the array in one pass. The width
doubles even on zero exits, so space grows exponentially with the
number of executed instructions.

```
lake build Rule30.DoubleRelayBobbinWeaveCounterCompact Rule30.DoubleRelayBobbinWeaveCounterAlphabet
python3 -m unittest discover -s tests -p test_double_relay_bobbin_weave_counter.py
python3 -m research double_relay_bobbin_weave_counter --x 2 --y 0
```

The [replay](double_relay_bobbin_weave_counter.py) executes the cell
table directly. Its default example passes through the following
instruction boundaries.

| Pass | Width | Label | X | Y |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 4 | 0 | 2 | 0 |
| 11 | 8 | 1 | 1 | 0 |
| 25 | 16 | 0 | 1 | 1 |
| 42 | 32 | 1 | 0 | 1 |
| 62 | 64 | 0 | 0 | 2 |
| 64 | 128 | 2 | 0 | 2 |
| 90 | 256 | 3 | 0 | 1 |
| 91 | 0 | | | |

The [tests](../../../tests/python/double_relay/test_double_relay_bobbin_weave_counter.py) also cover
all five instructions and all counter pairs at widths 2, 4 and 8, the
full cell alphabet of a five-label program, individual digit passes,
and rejection of malformed inputs.
