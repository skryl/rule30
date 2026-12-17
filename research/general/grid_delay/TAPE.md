# Two instructions on a reusable tape

Place five ones at sites −1 through 3. Write any binary word on
sites −30, −31, −32, … and leave all other cells low. This is a
literal input. The tape starts with the user's bits in order. No
execution trace is supplied. Let ordinary Rule 30 run.

At tick t, ray r denotes site `t+r`. The tape moves east in this
description. Four consecutive tape cells serve as the operands
p, q, z, w. Two successive instructions first change p and one of
the next two cells, then use their new values. The result is

```
(p, q, z, w)   →   (p, q, z, w XOR (p OR q)).
```

The new target w immediately controls a write into the **next**
tape cell. Subsequent rounds use different data. Farther west the
same finite seed produces an unlimited sequence of additional
storage cells.

## What to watch

The round marker is 28 zeros followed by three ones, on rays
−29 through 1. This test reads one current row. It succeeds
exactly every 8,192 ticks starting at zero, for **any** tape.
[Tape.detects](../../../Rule30/GridDelayFiveTapeRound.lean) proves
the equivalence. The [serial controller](SERIAL.md) lies to the
east of the work cells and sees the same clock on every input.

At any such marker T, read p,q,z,w at rays −30, −31, −32, −33.
All formulas below use the values at the start of the corresponding
instruction. Write `⊕` for XOR.

| Register | At T+512 | At T+1,024 |
| --- | --- | --- |
| Selector | `p₁ = NOT p` | `NOT p₁` |
| First scratch bit | `q₁ = q ⊕ NOT p` | `q₁ ⊕ p₁` |
| Second scratch bit | `z₁ = z ⊕ p` | `z₁ ⊕ NOT p₁` |
| Target | `w₁ = w ⊕ z ⊕ NOT (p OR q)` | `w₁ ⊕ z₁ ⊕ p₁` |

The two right columns describe separate physical updates on the same
row. The second takes its inputs from the first. Setting only p₁ to
a different value on a diagnostic copy changes which scratch bit
the second instruction toggles, and it also changes the target.
[Tape.execute and Tape.selector](../../../Rule30/GridDelayFiveTape.lean)
prove both statements.

At T+1,025 ray −34 toggles when the new target or the restored z is
high. In particular, when z is low the target alone decides whether
that cell changes. [Tape.write and Tape.choose_output](../../../Rule30/GridDelayFiveTapeUse.lean)
include the test with just the written target changed.

## Why another operation follows

By the next round the clock has returned to its initial configuration.
The four cells now contain

```
p′ = NOT p
q′ = q
z′ = z ⊕ NOT p
w′ = w ⊕ z ⊕ (q AND NOT p).
```

[Tape.running](../../../Rule30/GridDelayFiveTapeRound.lean) proves
this recurrence on the ordinary orbit. The first two instructions
are part of each round. The intervening steps after T+1,024 are not
a pause. They change the data presented to the next round.

The pair p,z visits all four values in four rounds. If q was
initially zero, [Tape.pulses](../../../Rule30/GridDelayFiveTapeUse.lean)
shows that one round with z low sends a zero to the next cell, and
another with z low sends a one. Both recur forever. For the all-low
work tape the first four rounds give the following replay.

| T | Start pqzw | T+512 | T+1,024 | Does ray −34 toggle next? |
| --- | --- | --- | --- | --- |
| 0 | 0000 | 1101 | 0000 | No |
| 8,192 | 1010 | 0001 | 1011 | Yes |
| 16,384 | 0011 | 1111 | 0011 | Yes |
| 24,576 | 1000 | 0010 | 1001 | Yes |

The first and fourth rows are the two unmasked cases. They start
with the same q, z and w but different values of the live selector.
At tick 32,768 all four cells have returned to zero.

## Preservation and growth

The word may have any finite length. Most of the preceding claims
also allow an arbitrary infinite tape.

* **At every tick**, two distinct initial tape prefixes of the
  same width remain distinguishable within their original interval
  of rays. Look at the greatest index where the inputs differ.
  All cells to its east evolve identically, so this bit differs
  forever. [Tape.preserved](../../../Rule30/GridDelayFiveTapeUse.lean)
  proves the claim. This preserves information even when individual
  cells change.
* **At a common return**, all four head bits and the next n cells
  recover their original values together. A sufficient period is
  `32,768 × 2^n`. Once everything to a cell's east is restored,
  a second application of the same XOR change restores that cell
  as well. See [Tape.tape_return](../../../Rule30/GridDelayFiveTapeStore.lean).
* **Beyond a finite input**, start with zeros. Compare the initial
  row with the moving row after the common period and its successive
  doublings. The rightmost differences define fresh, strictly deeper
  taps. [Tape.store](../../../Rule30/GridDelayFiveTapeStore.lean)
  gives every finite assignment to these generated cells on recurring
  visits. At the same visits the original input is restored and the
  head executes both instructions. A sufficiently deep generated
  bit also controls an arbitrarily long burst of the
  [local two-tick gate](FIVE.md).

For example, on literal tape `1010` the first six extra rays from
the replay are −35, −36, −38, −40, −42, −44. Over 64 returns they
show all 64 possible words. At each of those visits the four work
cells start at `1010` and become `1011` after 1,024 ticks.

The operation at the first four tape cells is fixed. Its output
does enter the next work cell. The deeper cells cannot send data
back toward those first four rays. Their recurrence and the
automatic writes give storage and reuse, without a demonstrated
general tape head, universal instruction set or stationary halt
detector.

## Replay

From the repository root run

```sh
python -m research.general.grid_delay.grid_tape 0000
python -m research.general.grid_delay.grid_tape 1010
python -m unittest discover -s tests/python/general -p 'test_grid_tape.py' -v
```

[grid_tape.py](grid_tape.py) builds the literal row and recognizes
rounds from the moving marker. The
[tests](../../../tests/python/general/test_grid_tape.py) check all
sixteen head inputs, the selector and output interventions, the
returns and generated extension, and the clock predicates on
every tick of a full controller cycle.
