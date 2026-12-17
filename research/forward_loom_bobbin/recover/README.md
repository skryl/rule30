# A polynomial reset for any Bobbin prefix

Fix the write cursor p and any finite word w in the [residue
FIFO](../fifo/README.md). Put L = length w. At any
prescribed sweep number

    n ≥ 24 L² + 10 L + 2

an appended suffix can take that prefix to **any target FIFO
state**. If the target has H residues, the sufficient suffix length is

    60 ceil(n/2)³ + 5 H

The bound counts initial residues. Both cursors are arbitrary.
[Recover.arbitrary](../../../Rule30/ForwardLoomBobbinRecover.lean) gives
a common schedule for every target. The schedule is chosen once
from p, w and n. Only the destination encoding varies.

At the displayed threshold this gives degree six in L and linear
cost in H. The earlier [Suffix.fixed](../../../Rule30/ForwardLoomBobbinSuffixErase.lean)
bound for m sweeps was 5^m (H+1) − 1. The erasure argument is the
same. A new compiler avoids nesting a key around the entire later
program at each sweep.

## Compiling the schedule

Choose entering phases for w, starting with p, so its descendants
vanish. The [shrink argument](../../../Rule30/ForwardLoomBobbinSuffixShrink.lean)
ensures such a phase list by the threshold above. Extra phases can
be appended freely after erasure. They still need to be realized by
the suffix.

Read the prefix in isolation with those phases. Call the resulting
exit list s. The suffix must see s and return t, where t is the
chosen entering list with its first entry removed and the target
cursor appended. Its final descendants must equal the target word.
These are precisely the inputs for [Drift](../drift/README.md).
The compiler provides the phase feedback, so the resulting FIFO
runs autonomously.

[RecoverTimer](../../../Rule30/ForwardLoomBobbinRecoverTimer.lean) sharpens
the compiler's bound to five residues per output letter for every
delay. For an odd delay 2j+3, place a passive payload between two
timers that wait 2j+1 sweeps. To build the odd timers, apply an
even delay recursively to a shorter odd timer. At the base, four
threes lower the cursor from four to three, k zeros emit k threes,
and a final three restores four. This puts the extra sweep entirely
in the two short timers. The same improved bound holds for arbitrary
boundary histories and continuation words, independently of reset.

## Concrete replay

The [Python compiler](forward_loom_bobbin_recover.py) chooses a
short erasing schedule by looking one additional sweep ahead. Among
five rotations it chooses the largest immediate decrease. If all
tie, it rotates the first offset to four and follows the expansion
in the shrink proof until a decrease becomes available. A shorter
valid schedule can be padded to any later date.

```python
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.recover.forward_loom_bobbin_recover import reset

p, w = 1, (4, 1, 0, 3)
target = (2, (1, 0, 2))
n, u = reset(p, w, target)
state = p, w+u
for _ in range(n):
    state = send(*state)
assert state == target
```

An erased prefix may have many descendants before it disappears.
The theorem bounds the installation size and sweep count. It
places no matching bound on the number of ordinary commands used
by a sweep. [Coda](../coda/README.md) applies the reset to
the two possible remainders of a generated counter.

```sh
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_recover.py
lake build Rule30.ForwardLoomBobbinRecover
```
