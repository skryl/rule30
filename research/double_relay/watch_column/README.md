# Two zeros on one column decide the Watch run

`Rule30.DoubleRelayWatchColumnTransfer` gives the
[Watch two-counter program](../watch/README.md) a shorter installation
and a one-cell detector with one bit of memory. Observe physical site
**2** continuously, starting at tick zero. Two consecutive zeros occur
if and only if Y is even and X is zero. This is exactly the halting
condition. The spatial test **000 at sites 1, 2 and 3** first succeeds
at the earlier of those two ticks. Both tests stay silent forever on
each nonhalting run.

The input is a unary Y count followed by a delimiter and a binary X.
All pairs are admitted. As in Watch, each Y instruction takes one
Rule 30 tick. The first and second program labels alternate in a raw
bit next to the rightmost one. They have different zero exits. Only
one exit enables the actual binary X decrement.

## Size and timing

Let w be the bit length of X, taking one digit for zero. Write T for
Y + 1 + 13w. In the namespace `Rule30.Two.Feedback.Five.Watch.Window`,
`index T` picks the nearest compatible [Flare key](../../compass_queue/flare_column/README.md).

```text
N = 10 + 8T − 11 floor((2T + 2)/3)
K = 29 + 13N
C = K + 9w
D = T + 53 + 26N
```

The finite patch occupies **9 through C − Y**, inclusive. Its western
period has 143 cells and its eastern exterior is blank. Its length
L satisfies 3L ≤ 23Y + 365w + 479. On a halting input the two zero
samples occur at D and D + 1, with 3D ≤ 55T + 939. The first spatial
hit is at D. The theorem makes no restriction on later hits after a
positive report. Every input has already shown both zero and one at
site 2 by tick 1.

| X | Y | Patch cells | Y contact C | Raw pin K | First 000 | First 00 completed |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 249 | 259 | 250 | 511 | 512 |
| 0 | 5 | 272 | 285 | 276 | never | never |
| 1 | 3 | 209 | 220 | 211 | never | never |
| 5 | 18 | 615 | 641 | 614 | never | never |

A fixed layout with capacity B ≥ Y + 1 can instead use B + 13w in
the formula for N. Its absolute stations stay fixed across all inputs
within that capacity. The report date still uses actual T in the
formula for D.

## Why the key is minimal

The 143-cell western background determines its own phase. A seven-bit
substring at phase zero occurs nowhere else in the period. Applying
this uniqueness to the backward profile of any valid opening at time
T forces N + 3T = 10 modulo 11. The key boundary is at 12 + 13N.
Its exact displacement formula and the initial phase at site 9 give
the necessary inequality

```text
36 + 39N ≥ 26T + 6.
```

The chosen N satisfies the stronger lower bound 26T + 140, enough
to arm the detector at tick zero. Subtracting 11 would already violate
the necessary bound. `minimal` and `nearest` cover both key polarities.
The minimum is among Flare keys on this initial western phase.

## Where computation meets the receiver

At tick Y, contact cell C first becomes one and site C − 1 holds the
current PC. One tick later C holds the complement of that PC. This
enables or suppresses the X decrement. At tick T the actual terminal
borrow at K drives the 17-cell key immediately to its west.

`Rig.moving` proves that, after translation, every ray at and east of
the X bank is exactly the corresponding ray from Watch for all ticks.
`Rig.dummy` gives the second compiler. It patches only the lower part
of that translated input using an inverse solver and a fixed stencil.
The solver needs the two boundary cells before each tick up to T,
without reading the final pin. The same PC and counter reader works
throughout the Y loop and every quiet spin step.

`install`, `pair` and `coupled` give the physical simulation and the
detector equivalences. `Rig.terminal` and `Rig.feedback` connect the
actual PC, written borrow and stationary alarm. `StateAt.read` and
`StateAt.unique` give the complete state readout on legal rows.

## Three interventions

Each experiment changes one physical cell on a separate trajectory.
The column observer retains all earlier samples, including the pair
that straddles the edited tick. On every enabled alternative the
first report remains at D and D + 1.

| Intervention | Tick | Site | New condition for a report | Theorem |
| --- | ---: | ---: | --- | --- |
| Final Y program counter | Y | C − 1 | X = 0 and Y odd | `Rig.select` |
| Written low-digit sign | Y + 12 | C − 7 | X = 1 or (X = 0 and Y odd) | `Rig.signEdit` |
| Terminal borrow pin | T | K | Opposite of the ordinary outcome | `Rig.pinEdit` |

The PC intervention yields the complete legal opposite-label row
with both counters unchanged. The sign intervention preserves every
higher opening digit while reversing the carry entering those digits.

## Reproduce

```sh
lake build Rule30.DoubleRelayWatchColumnTransfer
python3 -m unittest discover -s tests -p test_double_relay_watch_column.py -v
python3 -m research double_relay_watch_column 0 2
python3 -m research double_relay_watch_column 0 5 --edit pc
python3 -m research double_relay_watch_column 1 3 --edit sign --dummy
python3 -m research double_relay_watch_column 5 18 --edit pin
```

Python builds the same short patch used by the proof. The tests compare
both inverse compilers and independently replay every ordinary and
edited site-2 sample for a small example. Infinite silence follows
from the Lean proof.

The machine still has one Y countdown followed by one conditional
X operation. Detection and routing for arbitrary two-counter tables
remain open.
