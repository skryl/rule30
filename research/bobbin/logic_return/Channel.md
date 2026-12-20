# Which phase signals can a Bobbin word carry?

A single word between two fixed payloads can prescribe **any five
finite histories of the write cursor**, one per starting cursor.
Only the first transition must be a common translation modulo five.
[Lean proves this on the original five-rule source](../../../Rule30/BobbinLogicReturnChannelSchedule.lean).
Both payloads and the middle word stay identical across all five
initializations. The only input is the number of trailing zeroes,
from 0 to 4. The source still contains a high at every requested sweep.

This specifies a finite trace in advance. It leaves the resulting
payloads unspecified. To reuse the controller we also need the queue
to reproduce a usable instruction and data representation. The
result gives no physical halt detector and leaves universality open.

## Two sweeps

At a fixed cut, write p and q for the phases entering a block on two
consecutive sweeps. All arithmetic here is modulo five. Every word
takes this pair to

    (p + d, q + f(p)).

Here d counts its letters 3. The value f(p) counts letters 3 in the
word produced on the first sweep when the entering cursor was p.
[Every pair d, f is attainable](../../../Rule30/BobbinLogicReturnChannelProgram.lean).
For a number k, use k zeroes and a 3. The 3 advances p. The zeroes
produce k copies of the current phase, so they affect q exactly when
this phase is 3. Five successive blocks visit every first phase.
Use counts f(3), f(2), f(1), f(0), f(4), then d extra letters 3.
This costs at most 29 letters.

In the whole queue the first outgoing cursor becomes q. To get a
specific result g(p), choose f(p) = g(p) − p − d. Therefore even
a many-to-one function g is possible on the second sweep. Inserting
a [correcting word](../../../Rule30/BobbinLogicReturnChannelOrbit.lean)
between any two payloads still costs at most 29 letters.

The [Python search](bobbin_logic_return_channel.py) also finds shortest
words by breadth-first search through all 15,625 actions. The largest
shortest length is 16 in this enumeration. Lean proves the constructive
bound of 29. The tests replay the five binary appendants for all
3,125 second-sweep functions with fixed payloads on both sides.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_channel --target 34011 --left 34123 --right 114430 --shift 2
python -m unittest tests.python.bobbin.test_bobbin_logic_return_channel
lake build Rule30.BobbinLogicReturnChannelSchedule Rule30.BobbinLogicReturnChannelSharp
```

The example places 0001433433 between 34123 and 114430. The inputs 3
and 4 now produce the same second output.

| Initial cursor | After one sweep | After two sweeps |
|---:|---:|---:|
| 0 | 2 | 3 |
| 1 | 3 | 4 |
| 2 | 4 | 0 |
| 3 | 0 | 1 |
| 4 | 1 | 1 |

## Longer histories

The [branch compiler](../logic_branch/README.md) can give each first
phase its own action on the remaining history. Five constraints tie
those actions together. Here only a single path per phase matters.
For each path, first steer its input to a constant stream of 4s and
then steer this stream to the desired output. In between, add up to
four letters 1. They leave the 4s unchanged while supplying exactly
the [mass needed for compatibility](../../../Rule30/BobbinLogicReturnChannelPaths.lean).

For a complete queue, give each path its own history shifted by one
sweep as output. Then the actual cursor left by every sweep is the
requested input of the next. A final 0 followed by a 1 forces a cursor
change beyond the requested part, ruling out early exhaustion. Inverse
actions at the same finite depth compensate the two side payloads.

## Why a small reusable signal is restricted

An independent stream of entering phases behaves differently from
whole-queue feedback. Suppose each possible incoming history is a
state in a closed finite list of histories. Each letter acts
invertibly, and repeated applications of one word have period a
power of five. The [size bounds](../../../Rule30/BobbinLogicReturnChannelSize.lean)
are exact.

* With fewer than five states, every allowed word acts trivially.
* With five states, a single [numbering](../../../Rule30/BobbinLogicReturnChannelFive.lean)
  makes all actions rotations.
* With fewer than 25 states, the order of any two allowed words has
  no effect on the outgoing history.
* With 25 states, order can matter. On all two-phase histories,
  [letters 0 and 3 give a witness](../../../Rule30/BobbinLogicReturnChannelSharp.lean).

The same size obstructions apply after [normalizing by a common
reference action](../../../Rule30/BobbinLogicReturnChannelRelative.lean)
if entry and exit use different codes of the same depth. This limits
controllers that must transmit the same closed set of histories
from block to block. It does not bound what a changing queue can do.
