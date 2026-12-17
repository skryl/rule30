# A generated Rule 110 triple starts a five-tick chain

The [three neighboring answers](../contact/README.md) now start
an indefinitely running gate. Every five Rule 30 ticks the answer
of one gate becomes the first operand of the next. The other two
operands come from the initial western tape.

## One step

Read the following words in increasing site order, with the first
site as the low bit of a packed integer. Let R denote Rule 110.

| Tick | Sites | Contents |
| ---: | --- | --- |
| 0 | J−8 through J−1 | `223 XOR (2U + V)` |
| 0 | J through J+2 | C, NOT B, NOT A |
| 4 | J | G = R(A,B,C) |
| 5 | J−3 through J−1 | V, NOT U, NOT G |

All three inputs can be replaced independently. Each choice produces
the specified answer and restores the entire remaining program.
When the subsequent pairs are all 11, the output alternates indefinitely
because R(A,1,1) = NOT A. Any substitution that reverses one answer
then reverses every later answer.

Only three data cells, eight command cells and five ticks are needed
per step. The [six-tick strip](../../double_relay/reel_three/README.md) regenerates
a full width-three update. This gate carries one live value. In fact
`MovingReel.independent` proves that arbitrary changes to the three data
cells and the whole eastern half-line cannot change either new side
operand at any future visit, given the same programmed western half-line.
This bound concerns this particular command protocol.

## The first and all later answers

For five letters A through E, the [Holly route](../contact/README.md)
computes the first triple R(A,B,C), R(B,C,D), R(C,D,E). It enters the
chain at tick 103,081 and site −47,572. Starting with k = 0, the
answers occupy the following cells on one uninterrupted orbit.

```text
tick  103085 + 5k
site  −47572 − 3k
```

The first answer is the Rule 110 update of the three generated bits.
Subsequent answers use the previous answer and the next programmed
pair. The chain has unlimited duration and a single carried bit.
It supplies neither arbitrary Rule 110 depth across a growing line
nor an intrinsic halt alarm.

## Fixed periodic backgrounds

For any finite list of pairs followed by 11 forever, the full orbit
starts from a finite patch on the same two backgrounds. The eastern
background is zero. At site j the western background is the bit at
index `(12−j) mod 14` of `10000110010111`, counting from zero.

The last command region has a 20-site prefix before that period.
One tick translates the period by five sites. Five ticks combined with
the three-site drift preserve its phase. Each 14-site period includes a
synchronizing `010` pattern. Inverting the synchronizing marks through
the whole preparation gives the common original phase even when the
initial five letters and the number of prescribed pairs vary.

## Verification

[Carry](../../../Rule30/MovingReelCarry.lean) and [Chain](../../../Rule30/MovingReelChain.lean)
prove the command, substitutions and arbitrary iteration.
[Passage](../../../Rule30/MovingReelPassage.lean) and [Return](../../../Rule30/MovingReelReturn.lean)
connect the generated triple to this infinite program.
[Stock](../../../Rule30/MovingReelStock.lean), [Field](../../../Rule30/MovingReelField.lean)
and [Echo](../../../Rule30/MovingReelEcho.lean) prove the shared backgrounds,
alternation and control limitation. The main theorems in
`Rule30.MovingReel` are `levels`, `backgrounds`, `echo`, `changes` and
`independent`.

```sh
lake build Rule30.MovingReelEcho
make orbit_fast preload_fast
python3 -m research moving_reel_chain 00010 --full
python3 -m research moving_reel_chain 00010 --assign 111
python3 -m research moving_reel_chain 10101 01 00 01 01 10 10 01 --count 100 --full
python3 -m unittest discover -s tests -p 'test_moving_reel_chain.py'
```

The default replay loads a finite prefix sufficient for the requested
observations. `--full` constructs the finite patch with the proven
periodic tail. Both compare all commands, complete three-site stations
and outputs along the sampled trajectory.
