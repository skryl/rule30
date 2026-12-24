# Read a stored bit through any finite number of address changes

An [addressed write](README.md) can now pass its changed first
record to a sequence of instructions that keeps two live bits.
One is the current address B. The other, H, can be saved, read,
cleared or toggled. Changing B leaves H available. Reading H
also leaves it available. After the last request, H can decide
which of two new records changes.

The age of this stored bit is no longer fixed at one block.
Every intervening instruction still needs a prepared receiver,
and there is just **one independently stored bit** alongside B.
The value moves to a new physical position each time.

## What the cells do

Each instruction occupies 128 cells of prepared tape and takes
66 ticks. If the receiving block starts at moving index j and
the instruction starts at tick t, then the values at tick t + 56
are the following. Moving index k at time u means physical cell
k + u.

| Moving index | Contents |
| ---: | --- |
| j + 16 | Current address B |
| j + 17 | High marker |
| j + 22 | Stored value H |

Eight receiver words determine the operations. A read uses the
current address as a mask. A zero address exposes H and a one
address gives a high command for either value of H.

| Instruction | Next B | Next H |
| --- | --- | --- |
| Save | 0 | B |
| Zero | 0 | H |
| One | 1 | H |
| Toggle | B | H XOR B |
| Set | B | H OR B |
| Clear | B | H AND NOT B |
| Read | B OR H | H |
| Keep | B | H |

At tick t + 66 the next address is at j. Read also guarantees
a high marker at j + 1, ready for a conventional addressed write.
The H value travels in the next five-cell prefix and is visible
again as one raw site before the next operation.

## One address change, five requests

Start with an ordinary write to two zeros in fresh mode. A low
input changes Q and a high input changes P. In both cases the
new address is 1. The updated first record P′ becomes H.

Use five mask bits 10110. For each mask, set the address to the
mask and issue Read. The last mask is zero. Send the resulting
address to another write to two zeros. Here are raw results of
the native replay. The starting rows differ only at the original
address cell.

| Initial address | Write at tick 64 | Five read results | Write at tick 788 |
| ---: | --- | --- | --- |
| 0 | `1100011` | `10110` | `1100011` |
| 1 | `1111000` | `11111` | `1111000` |

The second and fifth reads expose P′. In between, the two read
commands are identical. The last answer changes the destination.
The [poll theorem](../../../Rule30/CouplerStripeSelectLatchPoll.lean)
allows arbitrary earlier and later masks. The [final write](../../../Rule30/CouplerStripeSelectLatchStored.lean)
uses the actual site written by the first operation. The sequence
of requests is prepared before either input is supplied.

## Why the bit survives

After crossing a blank interval the leading ten cells settle
into eight possible patterns. They encode four states, with
two possibilities per state. Both alternatives show B and H
at the same offsets. For each instruction the prepared word
meets this front in the last eight ticks of travel. The next
two ticks use a common boundary pair at each tick for every
possible input. This permits a passive inverse for the unused
tape, as in the [binary gate](GATES.md).

Only the five output cells nearest the front are needed for
the induction. They encode the next state under the same rule
for every possible eastern continuation. Each instruction
prepares the following one on the same orbit.

## Checks

* [Phase classification](../../../Rule30/CouplerStripeSelectLatchPacket.lean) and [literal register sites](../../../Rule30/CouplerStripeSelectLatchFlight.lean)
* [The eight operations](../../../Rule30/CouplerStripeSelectLatchRegister.lean) and [the physical handoff](../../../Rule30/CouplerStripeSelectLatchNext.lean)
* [Any finite program](../../../Rule30/CouplerStripeSelectLatchRun.lean), [delayed recall](../../../Rule30/CouplerStripeSelectLatchDelay.lean) and [a following write](../../../Rule30/CouplerStripeSelectLatchSteer.lean)

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_latch --mask 10110
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_latch
lake build Rule30.CouplerStripeSelectLatchStored
```

The scalar replay checks all eight instructions with all four
inputs. The native test also covers all 256 combinations of two
instructions and an initial two-bit state, followed by a read.
No test alters any cells during evolution.
