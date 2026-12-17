# A generated head selects the next physical instruction

A repeating list of three opcodes suffices for any Boolean operation
on a generated bit and a second raw input. In the XOR example, the
generated bit chooses between **COPY at −1,660** and **NOT at −1,638**.
The choice changes the arrival time by 45,892 ticks. The second
instruction's result immediately chooses the next operation, site
and date. The controller keeps going in one Rule 30 orbit.

[JumpSelect](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpSelect.lean)
proves the dispatch and intervention rules. [JumpEast](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpEast.lean)
allows a second finite input anywhere east of site 5,525. In the raw
XOR replay, just one extra initial bit at **5,696** supplies both
values of the second operand, for both original tapes and with or
without a flip of the generated bit. These particular second values
are computational checks. The Lean proof works for either actual
second value.

## An example with two initial inputs

Use [Penta Bridge](../../penta/bridge/README.md) on `10` or `01`. The generated
singleton is read at tick 2,776, site 2,749. It reaches the initial
pin at −1,638 at tick 7,163. A toggle at the generated sample alone
reverses the pin on either input. This is the three-command example
from [Skip](../switchback_skip/README.md).

The first instruction copies the singleton b. The next executed
instruction copies its own raw sample v if b is zero, and negates it
if b is one. The output is therefore b XOR v. No external operation
intervenes in the four trials below.

| Input | Initial 5,696 | b | Fresh v | Result | First two marks at −2,746 | Following question |
|---|---:|---:|---:|---:|---:|---:|
| `10` | 0 | 0 | 1 | 1 | 42,146 and 101,586 | 144,773 at −1,638 |
| `10` | 1 | 0 | 0 | 0 | 42,146 and 88,016 | 98,881 at −1,660 |
| `01` | 0 | 1 | 1 | 0 | 55,716 and 133,886 | 144,751 at −1,660 |
| `01` | 1 | 1 | 0 | 1 | 55,716 and 147,456 | 190,643 at −1,638 |

For b=0 the fresh cell is sampled at tick 53,011 at −1,660. For b=1
it is sampled at tick 98,903 at −1,638. In both branches the observed
v equals the complement of initial site 5,696. The same relation was
also checked in the four trials toggling the earlier generated sample.
Editing only v at the actual arrival is another way of reversing the
result. The proof allows either such edit and retains the complete
future receiver contract.

## The recurring program

The old pin p is zero for the western contact and one for the eastern
contact. In each active slot, pick bit `p + 2v` of the four-bit opcode,
numbering from zero at the least significant bit. The resulting bit
r becomes the next pin. If the current instruction index is j, the
next active instruction is **j+1+r**. When r is one, instruction j+1
executes a bypass instead of asking a question. Its encoded operation
has no effect on the pending r. The program need never know the
selected subsequence in advance.

The 16 equal-length keys each have six A/F operations and 24 spins.
[Jump](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJump.lean) verifies
them against the physical [Diagonal](../../forward_loom/b75_diagonal/README.md)
and [Apex Bridge](../../tag_relay_apex/bridge/README.md) interfaces.

| Incoming label | Action | Label after Diagonal | Label after Bridge |
|---|---|---|---|
| 5 | Ask western pin | 12 on low, 10 on high | 5 for r=0, 4 for r=1 |
| 6 | Ask eastern pin | 13 on low, 6 on high | 5 for r=0, 4 for r=1 |
| 4 | Bypass | 5 | 6 |

Each physical slot costs 13,570 + 32,300 = 45,870 ticks. A repeating
k-slot program admits an ultimately periodic common west. With the
Penta origin, [JumpPeriod](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpPeriod.lean)
bounds the western transient plus period by
`2^(2 (40037 + 45870 k)) + 1863`. For XOR, repeat `12 12 3`
in decimal. For any truth table g, repeat the three masks COPY, the
unary function g(0,·) and the unary function g(1,·). Changing g can
also change the actual raw samples reached on the new installation.

## Joining in progress

Use the [Long](../../tag_relay_apex/beacon_long/README.md) test with 19 blocks.
It checks 26 samples on column −2,746 spanning 7,534 ticks, or the
equivalent full word. Arm it at tick 7,163. Any two consecutive
matches identify both announced pins from their spacing.

| Gap between starts | Earlier pin | Upcoming pin |
|---:|---|---|
| 45,870 | west | west |
| 59,440 | west | east |
| 78,170 | east | west |
| 91,740 | east | east |

After the second mark starts, sample the western contact 10,865
ticks later or the eastern contact 43,187 ticks later, as indicated.
Even the shortest warning leaves more than 3,300 ticks after the
test is complete. The [listener](../../../Rule30/DoubleRelayBobbinTrackSwitchbackJumpHear.lean)
proves this with no prior slot count or program knowledge. It does
not recover the instruction index from the spacing alone.

## Verification and limits

```sh
lake build Rule30.DoubleRelayBobbinTrackSwitchbackJumpEast
make preload_fast orbit_fast
python3 -m research double_relay_bobbin_track_switchback_jump
python3 -m research double_relay_bobbin_track_switchback_jump --aux 1
TRACK_JUMP_FULL=1 python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_switchback_jump.py
```

The full tests check ten physical trajectories through tick 268,503.
They check the returning labels, entire 798-cell apertures, actual
input values and every complete signature on the sampled column. The
installer uses the same compact western program on both inputs and
computes a sufficient finite part of its light cone.

Only the first operand here is proved to come from a cyclic-tag write.
The second is a fresh physical cell whose location and operation are
selected by that write. This does not route all the output slots of
a [Rail](../../penta/rail/README.md) generation back into the following generation.
The possible gaps are bounded, and each opcode holds just one
Boolean truth table.
