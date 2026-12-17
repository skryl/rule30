# Two empty checks followed by a physical Track decision

A 35-cell check can miss twice and then send a westbound packet on
the third try, on one unedited Rule 30 orbit. Its position moves
**two sites east every 22 ticks**. The receiver stays at site zero.
A 59-cell patch suffices to test three separately set bits in this
order, with everything farther east free.

On the [eight-rule Track queue](../../track/singleton/README.md) the first two
positions are set to miss. The third receives a generated copy of
one real moving sample. A single generated low at tick 33 controls
the outcome, as verified by a separate one-cell intervention.

**Scope.** The Track constructor still selects a visit k and its
physical date in advance. These are three chances at the same gate,
with one actual queue sample. They do not provide three separate
queue reads, indefinite retries or an unknown-time halt detector.

## The switching rule

Use [Armed](../solo_armed/README.md) with the matching
137-periodic Steer plate west of J, where J ≥ 137. The initial marker
is A or B. Read each packed word with the low bit first.

* A sender in A cannot request a westbound launch on the next lap.
* B is the 32-bit word `0xea9c7f2a`. At a live B, **exactly the suffix
  001** on the next three cells requests a launch. In particular the
  word B followed by 000 can give the rightmost cell another chance.
* [Retry.detector](../../../Rule30/WatchHeadCanalSoloRetryExact.lean) identifies
  this 35-cell condition with the stationary alarm on every such orbit.
  The moving test is performed on the correct plate at J+k after 11k
  ticks. The stationary receiver simply asks whether site zero ever
  disagrees with itself 137 ticks earlier. It uses no moving address.

## Independent inputs

Choose an idle level u, then load this 59-bit word at J.

```
base(0) = 0x18e6680ea9c7f2a
base(1) = 0x1d66680ea9c7f2a
word    = base(u) + a·2^34 + b·2^44 + v·2^58
```

For all 16 assignments and every eastern continuation,
[station](../../../Rule30/WatchHeadCanalSoloRetryStation.lean) proves

```
the clock breaks  iff  a = 1  or  b = 1  or  v differs from u.
```

| First success | Marker position | Trigger tick | First clock break in replay at J = 137 |
|---|---|---:|---:|
| a = 1 | J | 0 | 554 |
| a = 0, b = 1 | J+2 | 22 | 578 |
| a = b = 0, v differs from u | J+4 | 44 | 604 |
| a = b = 0, v = u | Quiet lock at J+4 | None | Never |

The [first retry](../../../Rule30/WatchHeadCanalSoloRetryGate.lean) already
works with the first 45 cells alone. When a = 0, the initial b at
J+44 reappears at J+36 at tick 22 after a B → A → B return.
The [third input](../../../Rule30/WatchHeadCanalSoloRetryWire.lean) travels
farther west. With both earlier inputs low it produces a complementary
pair at J+48 and J+49 at tick 22. The pair reads 10 for idle and
01 for a request. Eleven ticks later the raw cell at J+41 is high for
idle and low for a request. Setting only this generated bit low forces
a clock break. Setting it high keeps the clock running forever.
[Veto](../../../Rule30/WatchHeadCanalSoloRetryVeto.lean) proves both interventions
even when monitoring the clock from the original tick zero.

## What reaches this gate from the eight-rule computer

For any payload P, input word w, chosen raw command k and distance
parameter n, let T be its [Singleton](../../track/singleton/README.md) date.
[Adapter](../../../Rule30/WatchHeadCanalSoloRetryAdapter.lean) and
[Clock](../../../Rule30/WatchHeadCanalSoloRetryClock.lean) put the source
on a common periodic western background with zeros sufficiently far
east. [Track](../../../Rule30/WatchHeadCanalSoloRetryTrack.lean) preserves the
literal program, moving tap and real command delays. The receiver
is prepared by a finite inverse calculation at initialization.

Here u = 1 and a = b = 0. At T, J+58 is the selected moving tap.
At T+22 the second check misses. At T+33 the value of the tap appears
at J+41. If low, the gate at J+4 sees 001 at T+44 and a packet heads
west. If high, the sender locks quiet. No one edits the running row.

[Result](../../../Rule30/WatchHeadCanalSoloRetryResult.lean) proves that on
each compiled halting input the three choices k = H−30, H−20 and
H−10 all succeed on their respective installations, where H is the
first empty command. For the fixed universal source table and any
input, halting is equivalent to **some** choice of k reporting. For a
nonhalting input every installed choice stays silent forever.

## Reproduction

```sh
make orbit_fast
python -m research watch_head_canal_solo_retry
python -m unittest discover -s tests -p test_watch_head_canal_solo_retry.py
lake build Rule30.WatchHeadCanalSoloRetryResult
```

The runner checks every local assignment. It also replays the raw
Track source commands and a separate small mounted rank-four example.
The full Track schedule is too large for direct tick-by-tick replay.
The tests compare scalar and accelerated observations and check the
diagnostic edit for all 19 starting alignments.
