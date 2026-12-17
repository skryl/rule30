# Autonomous closure stops short prefix growth

In the original [five-rule residue FIFO](../fifo/README.md),
suppose the same list of one to four entering phases repeats and the
first resulting word contains its initial word as a prefix. **The
entire FIFO state is then periodic within 232 sweeps.** The period at
that point divides the length of the phase list. The starting word
can have any length and any number of internal cursor changes.

[Seal.periodic](../../../Rule30/ForwardLoomBobbinSealResult.lean) proves the
claim. Only the first 59 blocks need be checked for phase closure.
[Clone](../clone/README.md) proved this finite criterion
and showed that the new increments eventually follow a substitution
under fixed external phases. Here the actual cursor constraints rule
out every nonempty terminal increment.

For example, a single 0 under externally supplied phases 43 produces
01. The descendants keep growing. The exit phases are 43 too, so the
second sweep would need an externally imposed change from 4 to 3.
On the other hand, [Gear](../gear/README.md) really closes
with the four entering phases 0420. Its word repeats after four sweeps.

## Both halves of a crossing

Let s be the list of entering phases, A the exit phases and F the
descendants. A balanced prefix x satisfies Fₛ(x) = x. Reading another
letter r after a prefix changes both A and F. At a point where the
output catches up with the input, its descendants have the form

    Fₚ(r) = a ++ [r] ++ b

The right part b is a new increment. Running the auxiliary queue
forward gives its terminal phase q. The left part a is the unmatched
suffix of the preceding input v, so that v = Fₛ(v) ++ a. Its exit
phases p are known. The phases entering a are recovered one sweep at
a time by subtracting the number of threes modulo five from the
current exit phase. Remove a from the input. Its descendants become
the new unmatched suffix. [Seal.trim](../../../Rule30/ForwardLoomBobbinSealLeft.lean)
proves this identity.

Each nonempty backwards step shortens v. Reaching a closed alphabet
of letters that always emit at least one letter therefore makes
the proposed crossing impossible. Otherwise, reaching an empty
suffix gives a balanced prefix and a possible directed edge from
that prefix's exit phases to q.

## A directed color certificate

The [independent replay](forward_loom_bobbin_seal.py) enumerates the
graph. For each live terminal q it follows all incoming edges to find
possible starting phases. Actual closure requires the right rotation
of q among them. No such pair occurs.

| Sweeps | Crossings | Distinct directed edges | Live terminals | Phase lists leading to live terminals |
|---:|---:|---:|---:|---:|
| 1 | 5 | 5 | 0 | 0 |
| 2 | 25 | 17 | 2 | 2 |
| 3 | 125 | 119 | 6 | 27 |
| 4 | 625 | 589 | 22 | 108 |

Lean uses a smaller [three-color certificate](../../../Rule30/ForwardLoomBobbinSeal.lean).
An edge may lose colors, but never gain one. Every live terminal has
a color missing from its own right rotation. This is enough for a
contradiction. [The finite checks](../../../Rule30/ForwardLoomBobbinSealTests.lean)
verify the relations directly, including both halves of each crossing.
Only a terminal with at least one color needs a backwards trace.
The relevant traces require at most 53 generations.
[Seal.painting](../../../Rule30/ForwardLoomBobbinSealFlow.lean) transfers
the checks through an arbitrary input word by induction on its length.

This excludes regrowth by a repeating short route that keeps its
current word as an exact prefix. Word replacement, growth on both
sides of a controller and changing or longer phase histories still
require separate analysis. General five-rule universality remains open.

## Replay

```sh
python3 -m research forward_loom_bobbin_seal
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_seal.py
lake build Rule30.ForwardLoomBobbinSealResult
```
