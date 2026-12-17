# A second write sends a command to unboundedly many receivers

A first switch changes B or C at home. The value just written
chooses D or E. **The resulting E controls writes arbitrarily far
away.** Each receiver updates a three-bit register. Its new C
returns as the next input and addresses one of two further targets.

Every receiver on the unextended program changes that destination
after one or two visits, forever. A single initial patch supports
all of them. The transmitter and receivers use ordinary Rule 30
on a blank line.

[Physical theorem](../../../Rule30/ForwardBroadcast.lean) ·
[Transmitter](../../../Rule30/ForwardBroadcastSource.lean) ·
[Propagation](../../../Rule30/ForwardBroadcastLine.lean) ·
[Return law](../../../Rule30/ForwardBroadcastCycle.lean) ·
[Replay](forward_broadcast.py)

## A direct run

Ray j occupies site t−j at tick t. Start with
`initial((0,0,0,1,0))` from the replay module. The transmitter's
five records occupy rays 64 through 68 in a 417-cell window.

* Tick 0 has ABC = 000. The low A selects C.
* At tick 6 the pair BC is 01. The new C selects E.
* At tick 26 the pair DE has changed from 10 to 11. The high E
  is the command.

The following nearby receiver uses rays 71 through 75. Each visit
starts 32,768 ticks after the previous one. Its five records are
called ABCDE again, independently of the transmitter.

| Visit | ABC +26 | DE +174 → +254 | Address | ABC +3558 | ABC +5020 |
| ---: | --- | --- | --- | --- | --- |
| 0 | 000 | 01 → 00 | E | 001 | 101 |
| 1 | 101 | 01 → 11 | D | 100 | 001 |
| 2 | 001 | 10 → 00 | D | 000 | 100 |
| 3 | 100 | 00 → 01 | E | 101 | 000 |
| 4 | 000 | 01 → 00 | E | 001 | 101 |

The first visit writes C = 1 at +5020. The second visit loads
that same 1 at +26 and uses it to toggle D while preserving E.
Reverse only the transmitter's E at tick 26 in a comparison copy.
The first load remains 000, the write at +3558 has B = 1 instead
of zero, and the result at +5020 has C = 0 instead of one.
The nearby dates are direct finite checks. The proof at arbitrary
distances uses separate schedules.

## The physical path

A finite [encoder](../../../Rule30/ForwardBroadcastSource.lean) takes
independent ABC at tick zero and DE at tick six. The six-tick
operation toggles B if A is one, C otherwise. Over the next
twenty ticks, a high selected value toggles E and a low one toggles
D. The other target survives in either case. Arbitrary substitutions
of the five records at tick six obey the same second gate.

The upper part of the initial patch is calibrated to the inputs
by a finite inverse scan. At tick 26 the 400 leading bits are
identical for all 32 inputs. The five adjacent records below those
bits run through all 32 settings. E lies 400 places behind the
front. The [wave proof](../../../Rule30/ForwardBroadcastWave.lean) checks
that 5,376 ticks after this row, the leading 4,260 bits are in
phase zero for E = 0 or phase eight for E = 1. Flipping just E at
tick 26 exchanges the phases. Changing D leaves the phase intact.

Allow eight further ticks in the E = 1 case so the actual phase is
zero. Call the resulting front f. Beyond it use the
[return levels](../balance/README.md) of this same finite row.
For any i take the first changed ray after 2^n ticks with
n = f + 12,803 + i. If the next first change is immediately
adjacent, use the doubled period instead. This supplies a receiver
whose first changed bit A toggles and whose next bit B has no
further period doubling.

All earlier rays return. The [clock proof](../../../Rule30/ForwardBroadcastClock.lean)
reflects that return through the finite preparation interval.
Consequently the actual six-tick and twenty-tick writes recur at
home before **every** delivery. Each operation finishes before
the next command for its receiver.

## What the receiver does

Let a, b, c be the loaded bits. Each station has a fixed assignment
of signs. Write Q for E with the station's input polarity, μ for
the two-visit change of C, and z for a fixed bias.

```text
Write      B′ = b XOR Q
Result     A′ = NOT a
           B′
           C′ = c XOR B′ XOR ((μ XOR Q) AND a) XOR z
Next load  A′, B′, C′
```

At the intermediate write, A and C each equal their loaded values
up to fixed signs. At the result the formula uses the actual new B.
The [finite tables](../../../Rule30/ForwardBroadcastPlans.lean) cover all
32 arrival classes and 16 three-bit return maps. Each schedule
also has two dates after load when D or E toggles according to
the loaded C, with fixed output polarity. This operation can occur
before the intermediate write on the same visit. From the second
visit onward its address uses the preceding result.

If μ is one, C reverses after two visits on every initialization.
If μ is zero, the schedules give a reversal on every visit on the
unextended seed. With independent input programming a stored bit
can disable that reversal. The [compiler](../../../Rule30/ForwardBroadcastInput.lean)
sets any first ABC and any first pair DE at one chosen receiver.
In particular it can request any first two destinations with both
target values still arbitrary.

## Which bits matter

The following [comparison runs](../../../Rule30/ForwardBroadcastEdit.lean)
are separate from the autonomous orbit.

* Reverse the transmitter's E at launch. The same receiver loads
  exactly the same triple. Only B changes at the write and the
  result's C is reversed. Reversing the transmitter's D instead
  preserves all three low trajectories from contact through tick
  2,128 after contact.
* Reverse just the receiver's B at the write. C at the result
  reverses, and so does the next visit's D/E address.
* Reverse just the receiver's C at the result. Every subsequent
  D/E address reverses.

These claims isolate each transfer. The upper calibration depends
on the initial inputs. The proof does not assert that a change at
tick six leaves that calibration valid for long-distance delivery.

## Limits and replay

The home command repeats at each receiver's launch. The changing
receiver addresses have period at most four. There is a lossless
mathematical return map on the entire higher suffix, but the
machine lacks a demonstrated way to recover an arbitrary previous
D or E as the next instruction. Higher records have no general
route back to the transmitter. Universality remains open.

```sh
lake build Rule30.ForwardBroadcast
make orbit_fast
python3 -m research forward_broadcast --short 0 --native
python3 -m research forward_broadcast --short 1 --choices ED --native
python3 -m research forward_broadcast --far 7 --mode 15 --native
python3 -m unittest discover -s tests -p test_forward_broadcast.py
g++ -std=c++17 -O3 -march=native tests/native/forward_broadcast_replay.cpp -o /tmp/broadcast
/tmp/broadcast
```

Python regenerates the 32 encodings and 512 schedules. The C++
runner takes only witness data from Lean. It checks 1,024 direct
long arrivals, all 32 inputs for every schedule, both command
phases, the reload for each specified mode and 320 complete short
visits. Long-distance tests assume the mode. The infinite proof
handles every mode and repeated visit without directly stepping
astronomical periods.
