# Regenerating two counters and branching on a fresh sum

The [original five rules](../../forward_loom_bobbin/fifo/README.md)
can add three to each of two unbounded counters on every six-sweep
round. Both controller words return unchanged. A final release
can keep the counters separate or combine them. The combined count
chooses between **actual exhaustion and unbounded growth** on the
same unedited binary queue.

Choose a number of rounds R and a set S of residues modulo five.
Enter any two natural numbers m and n as independent repetitions
of fixed 30-bit blocks. The tape empties exactly when

    (m + n + 6R + 2) mod 5 belongs to S.

[Reel.verdict and Reel.unlimited](../../../Rule30/BobbinLogicReelSource.lean)
prove both outcomes. A single mask works for all m and n. On a
negative answer the number of high positions grows by at least one
every three subsequent sweeps.

This is a restricted computation. The test is regular on the unary
inputs. A finite timing program supplies R in advance and is spent
during the run. The active pair regenerates, while the full timing
program has no proved way to restart itself. Universality and a
physical Rule 30 halt signal are separate questions.

## How the counters regenerate

The table is fixed at `10000, 00100, 01000, 0, 00110`. Each command
pops one bit and appends the selected word on a high. A sweep consumes
the bits present when it starts. The [residue FIFO](../../../Rule30/ForwardLoomBobbinFifo.lean)
keeps the write cursor modulo five and the ordered absolute command
phases of all highs. Here exponents denote repeated digits.

The two [controller words](../../../Rule30/BobbinLogicReel.lean)
W and E have 142 and 159 residues. They satisfy the following complete
six-sweep identities. Each path is the sequence of entering or exiting
write phases on those sweeps.

| Entering path | Initial segment | Exiting path | Descendants |
| --- | --- | --- | --- |
| 401414 | 1 | 401414 | 1 |
| 401414 | W | 414401 | 111 W |
| 414401 | 2 | 414401 | 2 |
| 414401 | E | 401414 | 222 E |

Consequently `1^m W 2^n E` becomes `1^(m+3) W 2^(n+3) E`.
The retained pulses come before the fresh ones. The entire pair
restores its entering path, so any finite array of independent pairs
shares the same two outer timing words.
[Reel.array](../../../Rule30/BobbinLogicBank.lean) locates every
pair on the actual run at every return through R. The final
release results below concern one pair.

The search started with individual letters that occur in their own
descendants after six sweeps. To extend such a match to the right,
adjoin the first unmatched output letter to the input and append its
new descendants at the updated phase path. To extend to the left,
use the last unmatched letter and invert its phase action. Joining
compatible paths produced the two arms. The Lean proof checks the
displayed identities directly, independent of how the words were found.

## Releasing the result

Two [release paths](../../../Rule30/BobbinLogicRelease.lean)
process the same pair differently. Both consume all 301 control
residues. Each arm contributes exactly one extra pulse on release.

| Additional sweeps | Exact counter output |
| --- | --- |
| 44 | `0^(m+3R+1) 2^(n+3R+1)` |
| 48 | `2^(m+n+6R+2)` |
| 49 | `d^(m+n+6R+2)` for any chosen digit d |

The last sweep sends residue two to the digit one beyond its entering
phase. The [outer words](../../../Rule30/BobbinLogicPayout.lean)
come from [Drift](../../forward_loom_bobbin/drift/README.md).
The front word leaves any chosen prefix z before the result. The rear
leaves nothing. Their total size for the 49-sweep path is at most
`120 (3R+25)^3 + 30 length(z)` residues. The initial pair adds
m+n+301. The [literal encoder](../../../Rule30/ForwardLoomBobbinSpoolInput.lean)
uses 30 bits per residue and 16 framing bits in total. Two initial
sweeps install the encoded FIFO.

Choose d = 4 for input to [Scale](../../forward_loom_bobbin/scale/README.md).
The resulting count can be doubled, tripled or multiplied by five.
Division by five works on multiples of five.

Choose d = 3 for the phase test. The prefix z emits the prescribed
test word and sets the write phase to zero. Each generated three
advances the cursor and vanishes. After 6R+50 sweeps from installation,
only the test word remains, at the phase given by the combined count.
The [32 test words](../../../Rule30/BobbinLogicMask.lean) have at
most nine residues each. After six more sweeps either no highs remain
or the cursor is four with no threes and at least one high other than
one. [Reel.increments](../../../Rule30/BobbinLogicMaskRise.lean)
counts the new highs on every further three-sweep interval.

There is also an exact two-way jump. Under the promise that the phase
is one or three, [Reel.redirect](../../../Rule30/BobbinLogicReelSource.lean)
returns either of two arbitrary successor FIFOs after five more
sweeps using [Exact](../../forward_loom_bobbin/exact/README.md).

## Testing the causal role of the new highs

The ordinary installation needs no intervention.
[Reel.resume](../../../Rule30/BobbinLogicReelResume.lean)
proves that the remaining controller accepts arbitrary lane values
at every checkpoint. For a diagnostic only, clear the last high
of the first lane at any positive return. That high belongs to the
three just produced by W. [Reel.veto](../../../Rule30/BobbinLogicReelVeto.lean)
proves that the eventual test sees the preceding residue modulo five.
The two continuations can take different absolute times.

For example, enter two empty lanes, R = 2 and S = {4}. The ordinary
counter reaches 14 and the queue empties. Clearing one new high at the
first return lets the second round proceed and changes the sum to 13.
The same mask now starts an unbounded run.

```sh
python -m research.bobbin.logic_reel.bobbin_logic_reel --rounds 2 --left 0 --right 0 --mask 16
python -m research.bobbin.logic_reel.bobbin_logic_reel --rounds 2 --left 0 --right 0 --mask 16 --erase 1
python -m unittest tests.python.bobbin.test_bobbin_logic_reel
lake build Rule30.BobbinLogicReelVeto
```

The [replay](bobbin_logic_reel.py) applies the five binary appendants
at every round. The checks compare complete FIFO states derived from
those bits. Bit q of the mask requests exhaustion at phase q.
