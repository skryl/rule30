# A fixed 64-cell detector for arbitrary finite rewrites

Read sites **−60 through 3** on every ordinary Rule 30 tick.
The detector accepts the following word, written in increasing
physical site order.

```text
1111011001100001011101001101000111100110110001110010101100111011
```

Use any finite list of [command rewrites](../../double_tape_pent/rewrite/README.md).
The gaps, the number of commands in any payload and the five starting
states are unrestricted. If the last state is zero the detector has
a proved **first** hit. Otherwise it stays silent forever. The empty
program tests the initial state.

[Remote.detect and Remote.first](../../../Rule30/DoubleTapeRemotePath.lean)
state both directions. The full namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote`.

## A two-counter application

Split each nonnegative operand into any number of even-width chunks.
A chunk of width w and distance k takes 3939 + 11k ticks for w = 2,
or 3209 + 365w + 11k in general. The Y bank includes at least one
chunk. X is debited. Its outgoing signal travels west and meets the
pending command for Y. This writes the actual bit that enables or
skips the second debit.

| Pending bit | Debit Y if | First hit if |
|---|---|---|
| 0 | X = 0 | X = 0 and Y = 0 |
| 1 | X > 0 | X > 0 and Y = 0 |

[Remote.live and Remote.effect](../../../Rule30/DoubleTapeRemoteDebit.lean)
recover both source words and their new digits from the same orbit.
The updated amounts are taken modulo their respective widths.
`iff_halt` proves the alarm condition. The [single-site experiment](../../../Rule30/DoubleTapeRemoteEdit.lean)
complements only the newly written command. The Y input remains
unchanged and the two rows of the table exchange roles.
`one` locates that cell in laboratory coordinates, `quiet` excludes
any earlier report, and `change` and `change_hit` cover the whole
edited continuation.

For X = Y = 0, two bits apiece, a zero first gap and a second gap
of 513, the second pass alone takes 9582 ticks. Set the pending bit
to 1. The ordinary run has no report. Flip just site **407551**
at tick **4453**. The first match now occurs at **2801599**.
The simulation checks the whole 64-bit word at every tick through
that date. Both runs use the same initial patch.

```sh
lake build Rule30.DoubleTapeRemoteEdit
make preload_fast orbit_fast
python3 -m research double_tape_remote 0 0 --gap 513 --scan
python3 -m research double_tape_remote 0 0 --gap 513 --edit --scan
python3 -m unittest discover -s tests -p test_double_tape_remote.py
```

## Why the alarm stays fixed

Let T be the sum of the rewrite durations. Choose m = 20 + floor(T/4).
The initial station is at site 65 + 120m. Its location is computed
from the lengths alone. The possible first report date is

    T + 78 + 820m.

At T the final state leaves a bit and a high guard next to the
[velocity selector](../../two/five_velocity/README.md). A low bit launches a
westbound marker. A high bit launches an eastbound marker instead.
The western receiver starts wholly inside a period-101 background.

1. [Recovering the stock backwards](../../../Rule30/DoubleTapeRemoteRead.lean)
   bounds the initial nonperiodic region by a linear function of T.
   A light cone then gives the undisturbed stock at every detector
   cell through the launch.
2. [The first twelve detector cells](../../../Rule30/DoubleTapeRemote.lean)
   fix the stock phase. At that phase the last detector bit differs
   from the stock. The eastbound marker therefore leaves the detector
   silent at all times.
3. [The westbound marker](../../../Rule30/DoubleTapeRemoteWest.lean) travels
   six sites in 41 ticks. Before arrival the phase check leaves
   only offsets divisible by 101. The clean region excludes distant
   candidates. For the approach 101 ticks early, the deciding bit
   is computed from 45 known cells. At the exact arrival the marker
   supplies the missing bit.
4. [The general alarm theorem](../../../Rule30/DoubleTapeRemoteAlarm.lean)
   applies to any computation delivering the same bit, guard and
   left tape at a known time. [The encoder](../../../Rule30/DoubleTapeRemoteCode.lean)
   uses a common period-101 western word and blank east. The rewrite
   patch has between 25T + 2159 and 25T + 2259 cells, entirely
   east of the detector.

This is a first-hit guarantee. The accepting continuation can have
other matches. The construction removes the pass-length limit from
the [earlier fixed alarm](../../double_tape_pent/rewrite_report/README.md).
It still requires a finite program with known total runtime. The
Y command depends on the physical X result, but an unlimited supply
of updated operands from one finite installation remains open.
