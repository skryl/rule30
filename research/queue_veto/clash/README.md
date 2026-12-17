# Bobbin exhaustion and one fixed Rule 30 alarm

Two independently supplied n-bit words u and v are compared in
the original Bobbin tag system. They select literal X/Y records
followed by one zero. The following events are equivalent.

* The Bobbin queue eventually empties.
* A particular phase-three command consumes a generated one and
  appends a single zero.
* The Rule 30 orbit ever contains **01 at sites 0 and 1**.
* The vertical trace at site zero loses its 13-tick recurrence.
* The two words agree.

The same passive detector works from initialization at all widths.
The detector reads neither the tape nor the command counter.
The [summary theorem](../../../Rule30/QueueVetoClashResult.lean) includes
the actual moving command, its raw physical tap and two distinct
diagnostic interventions.

This result covers one restricted input language. Its initializer
contains a redundant literal equality circuit and one scheduled
opportunity per width. It does not solve the unrestricted Bobbin
halting problem.

## What is computed

With one bit per operand the selected source command is 190998.
On 1 versus 1 the queue empties at command 191440. On 0 versus
1 it settles into a 200-command cycle. In both cases the physical
launch time of the selected command takes 191408 binary digits
to write down. The proof treats those physical times symbolically.

In general write m for the number of mismatches. The
[ordinary source theorem](../../../Rule30/QueueVetoClashEnd.lean) gives

* **m = 0**. The first empty command is 184905n+6535.
* **m > 0**. From command 184905n+6535−45m the entire tape repeats
  every 200m commands. There are 20m permanent high positions
  alternating between residues one and two.

Neither the initializer nor the observer uses m, the decision or
either of these dates. At every width all **4ⁿ initial rows** are
[distinguishable](../../../Rule30/QueueVetoClashRows.lean). In particular,
even the 2ⁿ agreeing words give [different physical launch dates](../../../Rule30/QueueVetoClashDates.lean).
The same comparison circuit and schedule serve all those dates.

## Literal source encoding

Use the [Clash](../../forward_loom_bobbin/clash/README.md) digits 2 and 3. In
the actual input 2 means YXXXXX and 3 means XYXXXX, where X = 01000
and Y = 00100. Append XXXX once, then a single zero. Two complete
sweeps leave precisely these digits in the FIFO of absolute high
positions modulo five, with write position zero.

For a pair of literal bits a,b let ¬ indicate complementation.
Write K = 332333 and H = 323333. The following table gives the
three consecutive fields of A(a,b) and the five of B(a,b).
All per-bit choices have equal lengths. No field requires comparing
the bits.

| Word | First | Second | Third | Fourth | Fifth |
| --- | --- | --- | --- | --- | --- |
| A(a,b) | 3²⁴ if a else K⁴ | K⁵ if b else 3³⁰ | 3⁶ if a else K | | |
| B(a,b) | K | K if a else 3⁶ | H⁵ if b else 3³⁰ | K⁴ if a else 3²⁴ | K⁴ |

Build the digit word in the following order.

1. For each pair a,b in order, use four copies of A(a,¬b) A(¬a,b).
2. Append 80n copies of K.
3. Append B(1,1).
4. For each pair a,b in order, use nine copies of B(a,b) B(¬a,¬b).

This produces 15480n+544 X/Y records. Each supplies an
[explicit earlier append](../../../Rule30/QueueVetoClashWrites.lean).
The [local identities](../../../Rule30/QueueVetoClashTile.lean) and
[bank proof](../../../Rule30/QueueVetoClashLayers.lean) show how the front
bank retains mismatches. The rear bank contributes extra records
on agreement, but those records all disappear. The two effects
keep the decision tape length independent of the data.

## The generated decision

At command 184380n+6495, the front bank has length 40n+80m,
followed by 80n zeros. The fixed marker starts with three zeros,
then a high. Advancing another 120n+3 commands leaves exactly
80m zeros before that high. Meanwhile each mismatch causes 100
cells of new appends. The rear bank has length 360n−180m, canceling
the two increases. Thus at **J = 184500n+6498** the whole queue has
length **L = 360n+32**. The head is high precisely on agreement.
This [actual command](../../../Rule30/QueueVetoClashHead.lean) writes a
zero or skips. The subsequent exhaustion equivalence follows
from the [survivor calculation](../../../Rule30/QueueVetoClashHalt.lean).

## Physical implementation and limits

The [late equality receiver](../compare/README.md) installs the
five Bobbin rules and checks the n literal pairs in 33n ticks.
The physical path is the Binary clock projection using the initial
tape age. That age belongs to the invariant and is not computed by
the installer. After the real command J launches, the selector
starts and later crosses that very head tap with the same raw
value. On agreement the entire local response fits **before J+1**
for any common alignment k from 0 through 541199. The fixed-site
alarm equivalence itself holds for all k.

Flipping the physical tap at launch excludes all parses retaining
the old head bit and changes the later crossing. In a separate
experiment, flipping just the crossing cell silences the alarm
forever. The first edit can disturb the earlier preparation. Its
effect on the final alarm is not established. Neither edit is used
in the autonomous proof.

The marker is a source-level predictor of exhaustion for these
inputs. The physical comparison also has access to the literal
pins. The result leaves open how to detect an unrestricted
computation whose decisive command is unknown at initialization.

## Reproduce

```sh
lake build Rule30.QueueVetoClashResult
python3 -m unittest discover -s tests -p test_queue_veto_clash.py
python3 -m unittest discover -s tests -p test_queue_veto_compare.py
python3 -m research queue_veto_clash 1 1
python3 -m research queue_veto_clash 0 1
```

The Python replay compares ordinary tag commands with an independent
one-position FIFO, checks the two extremes of the alignment window
and replays the physical receiver with shortened preparation and
flight delays. Lean proves the full schedules and infinite claims.
