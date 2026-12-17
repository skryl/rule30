# A strict prefix extension cannot keep a short autonomous route

Fix any finite word of high residues and a proposed repeating list
of one to four entering phases in the original [Bobbin FIFO](../fifo/README.md).
Suppose the word after the first block of sweeps extends the input
as a prefix. **The phase list repeats forever if and only if the first
block closes and the resulting residue word equals the input.**

[Wrap.oneCheck](../../../Rule30/ForwardLoomBobbinWrapResult.lean) reduces this
question to a single block. If the extension is strict, the phase
list must fail by the 59th block at the latest. Interior cursor motion
and the length of the starting word are unrestricted.

[Clone](../clone/README.md) proved that successive increments
eventually follow a substitution, even with externally imposed phases.
[Seal](../seal/README.md) ruled out a nonempty terminal
increment when the phases really close. One possibility remained.
The system might keep growing temporarily, then erase its final
increment and settle down. The new result excludes that last erasure.

## A right fringe cannot disappear at unchanged phases

Use Aₛ for the exit phases under a list s of entering phases, and Fₛ
for the descendants. [Wrap.law](../../../Rule30/ForwardLoomBobbinWrapFlow.lean)
allows an occurrence anywhere in the output

    Fₛ(w) = x ++ w ++ y

Start an auxiliary queue at (Aₛ(w), y). Each step consumes one
letter, appends its descendants and updates the phases. At **every**
partial consumption, a nonempty current word cannot disappear in a
whole generation while returning the same phase vector.

This restriction comes from the self-occurrence. An arbitrary word
can erase at unchanged phases. Five threes do so in one sweep. For
a self-occurrence the proof reduces all possible right fringes to
one-letter crossings and checks each trajectory. An erasure during
the current generation implies that two whole generations from its
start are already empty. Consequently only the last two generations
of a draining trajectory require individual erasure tests.
[Wrap.early](../../../Rule30/ForwardLoomBobbinWrapGuard.lean) proves this
shortcut.

| Sweeps | Letter crossings | Partial consumptions | Longest walk | Nonempty erasable states | At unchanged phases |
|---:|---:|---:|---:|---:|---:|
| 1 | 5 | 3 | 3 | 1 | 0 |
| 2 | 25 | 19 | 7 | 7 | 0 |
| 3 | 125 | 1,284 | 223 | 55 | 0 |
| 4 | 625 | 26,576 | 3,602 | 480 | 0 |

These counts use the [replay](forward_loom_bobbin_wrap.py), which
stops on the first closed alphabet or empty queue. Each partial
consumption is counted within its own crossing path.

## Can a Spool reserve regenerate?

[Spool](../spool/README.md) needs a reserve sending the
successive entering phases 4343 to 4444. For any whole occurrence
as above, suppose Aₛ(w) = 4444 and y preserves cursor four on the
next sweep. [Wrap.identity](../../../Rule30/ForwardLoomBobbinWrapResult.lean)
proves that s itself must be 4444, both fringes are empty and every
letter of w is 1.

The only crossing settling at 4444 is a lone 1 at 4444. Thirteen
other partial consumptions visit 4444. Every one immediately changes
the next cursor. [Wrap.trail_ok](../../../Rule30/ForwardLoomBobbinWrapTrail.lean)
checks this extra cursor while following the crossing.

[Wrap.spool](../../../Rule30/ForwardLoomBobbinWrapResult.lean) therefore
rules out a regenerated inverse lasting five sweeps whenever the
left fringe preserves cursor four for one sweep. The right fringe
is then arbitrary. The original finite reserves can still change
representation between rounds. General five-rule universality
remains open.

## Replay

```sh
python3 -m research forward_loom_bobbin_wrap
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_wrap.py
lake build Rule30.ForwardLoomBobbinWrapResult
```
