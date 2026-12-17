# Two genuine generated taps meet across any gap

At the same cyclic tag command, two generated symbols appear on
the actual Binary Queue taps **K + 1** and **K + 2**. One travels
west. The other stays on its moving rank. A local Rule 30 gate
accepts the pair regardless of their original spacing.

The [Lean certificate](../../../Rule30/CopperDartResult.lean) uses the four
[Fuse inputs](../fuse/README.md) at every size n. The gate sends a
packet before the next source command on 00, 01 and 10. A fixed
receiver sees the first 01 at sites 0 and 1 after exhaustion. Site
zero breaks its period-13 rhythm the next tick. Both tests stay
silent on 11 as the queue writes forever.

The encoder targets K = 92 + 14n. It uses a backward fit that can
change many initial cells between inputs. This solves the spacing
problem for one scheduled pair. Reading an arbitrary command with
a sender that stays ready for an unknown time remains open.

## How the two operands arrive

[Rank](../../../Rule30/CopperDartRank.lean) fixes the moving header of the
seven-rule program and finds the first head ray R. At the intended
read, place a at R and try a blank half-line to the west. For
H = 128 · 2^(K+1), the rightmost change after H moving ticks is R.
After 2H ticks it is R − g. The [gap proof](../../../Rule30/CopperDartGap.lean)
gives 1 ≤ g ≤ 4H. The distance can depend on a. The rank addresses
stay unchanged when R − g itself and every site to its west are
replaced.

Put the complement of b at R − g. Leave the g − 1 intervening
sites low. In h = max(0, floor((g − 2)/2)) ordinary ticks the
[blank corridor](../../../Rule30/CopperDartFlight.lean) shrinks to zero,
one or two cells between the contacts.

```
         second tap              head tap
command T   !b  0  0  0  0  0  0  0  a
              ↘                    ↙
T + 1          !b  0  0  0  0  0  a
                 ↘              ↙
T + 2             !b  0  0  0  a
                    ↘        ↙
T + 3                !b  0  a
```

The [gate](../../../Rule30/CopperDartGate.lean) sees the following relative
coordinates. All sites east of the gate inputs are free.

| Initial gap | Tap carrying !b | Incoming a | Packet delay after meeting |
| --- | ---: | ---: | ---: |
| 1 | 33 | 34 | 87 |
| even | 29 | 31 | 74 |
| odd and at least 3 | 28 | 31 | 74 |

Both the [adjacent gate](../../../Rule30/CouplerAdjacent.lean) and
[spaced gate](../../coupler/nand/README.md) produce the same 16-bit packet
`0x0adb` for NAND true. The quiet pair enters a permanent lock.

## What is scheduled

After consuming the original tape and, on the short branches,
copying n generated records, the [moving parse](../../../Rule30/CopperDartRead.lean)
at K begins with the generated a and b. Their values on these
families are known from the original input code. The second input
to the gate is now the complemented symbol on its own physical rank.

Let e₀ and e₁ be the two Fuse elapsed strobe counts, independent
of a. The encoder offers two [calendars](../../../Rule30/CopperDartPlan.lean).

* A constant stride of 640 ticks puts command K at T = 640 e[b].
* A stride of 640 e[1−b] puts all four reads at T = 640 e₀ e₁.

The [installer](../../../Rule30/CopperDartSocket.lean) fits the lower strip
to the meeting and inverts to tick zero. Both periodic backgrounds
are fixed. A common number L of 41-cell Canal links is chosen for
each calendar and n. Each link adds 129 ticks, giving the detector
time T + h + packet delay + 129L. The installation allows enough
travel to pass the [upper bound](../../../Rule30/CopperDartBounds.lean) on
all three draining source executions. The receiver reads every tick
from initialization and uses no dates.

## Causality

On a diagnostic copy, assign the head at command T and the second
tap at T + h. All 16 assignments of original and replacement pairs
give exactly the reassigned [all-time response](../../../Rule30/CopperDartDiagnostic.lean).
Changing the head invalidates every old-head parse. At the collision
the [shifted clock](../../../Rule30/CopperDartVeto.lean) still parses the
generated pair. After an isolated second-tap flip any compatible
two-symbol parse must preserve the first symbol and change the second.
The ordinary installations have no interventions.

## Checks

```sh
lake build Rule30.CopperDartResult
python3 -m unittest discover -s tests -p test_copper_dart.py
c++ -O3 -std=c++17 -march=native native/copper_guard_bank.cpp -o /tmp/dart-bank
python3 -m research copper_dart --rank 17 --native /tmp/dart-bank
python3 -m research copper_dart --rank 22 --native /tmp/dart-bank
```

The native replay independently checks the rank search and both
rightmost changes on four inverse-fitted 128-cell strips. At k = 17
the reference tap is −32 and the two gaps are 3 and 6. With two
setup ticks and the minimum safe receiver distance, 00 and 01 first
report at 463, 10 at 723 and 11 enters the lock. At k = 22 the
reference tap is −47 with both gaps one, and the positive reports
come at 476. The finite-cone tests also cover all
reassignments at six spacings.

These smaller ranks test the physical interface. The first Fuse
command K is already 92. The source schedules are checked separately.
The full installations and infinite silence rely on Lean.
