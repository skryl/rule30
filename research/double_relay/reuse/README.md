# Two writes to the same Rule 30 register

A physical pair of rays receives two independent debits. On a restricted
family of openings, Rule 30 sends the result of the **second** debit into
an arbitrary-width subtraction, a packet receiver and the next round.
All rounds run on a single initial row. The [guarded digit](../guard/README.md)
provides the first write.

## Local experiment

Use right-moving coordinates. Ray `j` at tick `t` is physical site
`j+t`. Packed integers have the westernmost ray in bit zero. With
`W(d) = 1941737 + 16*floor(d/2) + 512*(d mod 2)`, install these 70 bits.

| Rays | Value | Purpose |
|---|---|---|
| 0–21 | W(d) | Main digit, high at 4 and low at 9 |
| 22–23 | q+2 | First command and true guard |
| 24–45 | 2228868 | Fixed separating word |
| 46–67 | W(2) | Eastern digit, high at 50 and low at 55 |
| 68–69 | c+2 | Independent eastern command and true guard |

The exterior on both sides is arbitrary. For every `d ∈ {0,1,2,3}`
and both command bits, `Loaded.twice` gives the following values.

| Tick | Main rays 4,9 | Eastern rays 50,55 | Other observations |
|---|---|---|---|
| 0 | d | 2 | q and c present |
| 11 | u = (d−q) mod 4 | 2−c | Eastern high is 1−c |
| 13 | | | Guarded high bits of both new values at rays 0 and 46 |
| 40 | (u−(1−c)) mod 4 | | Second write to the original pair |

`Loaded.control` allows independent replacement of the two main bits at
tick 11 by **any** digit U, the eastern high at that tick by E, and
the eastern emission at tick 13 by P. The two emissions before the final
replacement are `floor(U/2)` and E. The main result at tick 40 is
`(U−P) mod 4`. This distinguishes dependence on stored data, on the computed
eastern high, and on its later emission. Lean verifies all 256 assignments
and uses three-tick bounds on the unknown exterior.

There are two choices for the western tape. With `parallel`, the first
high already enables a separate binary bank while the second write is
in flight. For any `0 ≤ a < 2^k`, command `s=floor(u/2)`, final value
`a′` and terminal borrow `r`, it gives `a′+s = a+2^k*r` and
`r = s AND (a=0)`. The construction below uses the later sign instead.

## Reusing the second result

Set `q=1` and `d=1+2b`. The first debit gives `2b`. For fixed b, the
border at rays 0 and 1 has a common history through tick 41, including
when E and P are changed independently. At tick 40 rays 0 through 5
read `1 0 0 0 h 1`, with h the second high bit. Two ticks later rays
0 and 1 are `(1−h,1)`. Replacing h alone reverses the output and preserves
every earlier ray at handoff.

This yields `Reuse.tile b` in the guarded interface. Relative to the
incoming c it consumes 68 rays in 42 ticks and sends `b XOR c`.
The compiler prepares the western tape from b and the next operation,
independently of c. Theorems `send`, `steer` and `Cut.switch` include the
two writes, guarded delivery and the physical one-cell alternatives.

Choose b true and place a zero-initialized k-bit bank and the
[packet recapture circuit](../guard/README.md) after the second emission.
Let E and A denote the **measured** eastern pair at tick 11 and main pair
at tick 40 of a pass. The signal `1−c` debits the bank, the receiver
stores its outgoing borrow in a packet and the packet supplies the next c.

| c | E | Main at 11 | A | Closed bank | Receiver state | Next E |
|---|---|---|---|---|---|---|
| 0 | 2 | 2 | 1 | 2^k−1 | 4 | 1 |
| 1 | 1 | 2 | 2 | 0 | 0 | 2 |

`sustained` proves `E+A=3`, `E_next=A` and `A_next=E` for every pass
and every prescribed sequence of bank widths. Each pass lasts
`239+13k` ticks and moves the incoming site west `114+9k` places.
The constant-width input is blank to the east beyond its guard. Its
left tail eventually repeats, with the sum of the additional preperiod
and period bounded by `2^(478+26k)` after the first `353+22k` cells.

At any pass beginning at time T and site S, toggle one of these cells.

| Signal | Tick | Physical site |
|---|---|---|
| Eastern high | T+11 | S−7 |
| Emitted command | T+13 | S−9 |
| Main high after the second write | T+40 | S−24 |

`persistent` and `opposite` prove that this single intervention changes
the next command, exchanges the digit values on every later round,
and reverses all later receiver states. At each later width k the two
closed banks sum to `2^k−1`. They differ whenever k is positive.

Only one bit of independent information crosses this interface. Its
two-bit representation uses values 1 and 2. Each main pair receives
two writes, and each subsequent round uses a fresh pair and bank.
Growing widths are supplied by the tape. Repeated updates to two
independent, unbounded stored counters remain open.

## Check and replay

The Lean declarations are in `Rule30.Two.Feedback.Five.OutPort.Reuse`.
The Python runner evolves packed Rule 30 rows. The tests also probe
absolute sites with `orbits.sample`, including all three local edits.

```sh
lake build Rule30.DoubleRelayReusePersistent
python3 -m unittest discover -s tests -p test_double_relay_reuse.py -v
python3 -m research double_relay_reuse 1 3 6 2 8
python3 -m research double_relay_reuse 1 3 6 2 8 --edit 2 main
```
