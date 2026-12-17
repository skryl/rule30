# Five rules, three generated decisions and delayed raw readback

The same Rule 30 installation supports a fixed 01 detector and a moving
reader for the five-rule queue. Two bits in a 160-bit **source** word select
between exhaustion and unbounded growth. On the growing branch an infinite
family of distinct lines of descent is present in the decoded queue. Each
pending symbol has a physical cell whose alteration changes the corresponding
later head cell on the ordinary observation schedule.

**The launch schedule remains essential.** Rule 30 evolves autonomously.
The observer uses the tape and command to choose a delay. The results below
give raw transport and a fixed alarm for this family. They leave open whether
the raw dynamics can use growing memory to choose further commands or to
trigger a halt on an unrestricted computation.

## Replay

From the repository root, run

```sh
python3 -m research.bobbin.seam.bobbin_seam --limit 12000
python3 -m unittest discover -s tests/python/bobbin -p 'test_bobbin_seam.py'
lake build Rule30.BobbinSeamResult
```

The [replay](bobbin_seam.py) steps the ordinary binary queue. It records
parent indices for inspection after each step. The [tests](../../../tests/python/bobbin/test_bobbin_seam.py)
also compare decoded clock ages and check a raw Rule 30 perturbation on a
small independent row. They do not enumerate the enormous physical spacetime
diagram. The [Lean root](../../../Rule30/BobbinSeamResult.lean) supplies the
all-time arguments in `Rule30.ForwardLoom.Bobbin.Fifo.Seam`.

## The literal word

Remove the first bit and advance the command modulo five. A one appends
the corresponding word in `10000, 00100, 01000, 0, 00110`. A zero appends
nothing. All command indices below start at zero in the 160-bit source.
The installed queue prepends `Weft.lead 2` zeros, a fixed multiple of five.
Add this constant to every index for the installed commands. Physical
Rule 30 tick counts are different again.

A digit `r` denotes a block of length five having a single one at offset
`r`. The [initial word](../../../Rule30/BobbinSeamRaw.lean) contains

* fifteen blocks for `022042144221111`
* two literal blocks `a0000` and `b0000`
* fifteen blocks for `142314440142441`.

Only **source sites 75 and 80** vary. This is a statement about the binary
input. The physical encoding also installs a guard on the inputs.

## Three returns

Commands 235, 240 and 1913 read `a OR b`, `a AND b` and `a XOR b`.
The first two have phase zero, with appendant `10000`. The third has
phase three, with appendant `0`. Here `i.k` means offset `k` of the
actual append by command `i`. Every listed parent read a one.

| Input | OR parent | AND parent | XOR parent | Bank cut | First empty |
| --- | --- | --- | --- | ---: | ---: |
| 00 | 86.0 | 94.0 | 1836.4 | 1166 | never |
| 01 | 80.0 | 86.0 | 1864.2 | 1246 | 2159 |
| 10 | 75.0 | 86.0 | 1864.2 | 1246 | 2159 |
| 11 | 75.0 | 80.0 | 1899.1 | 1326 | never |

[Origins](../../../Rule30/BobbinSeamOrigins.lean) checks the parents and
links each emitted bit to its later command. At 235 changing only the head
of the source queue reverses exhaustion for all inputs. At 1913 the same
holds. When the original OR is one, independently substituting `c,d` at
offsets zero and five of the queue at 235 gives exhaustion exactly when
`c XOR d` is one, with unbounded growth otherwise. These are **logical
queue substitutions** in [Cross](../../../Rule30/BobbinSeamCross.lean).
They are separate from the raw cell diagnostics below.

### What the bank adds

To inspect a binary queue, record its next write position modulo five and
the residue of each pending one by absolute command number. A sweep consumes
all currently pending ones and leaves their descendants. A pop consumes
the next one including any preceding zeros. In this notation, write
`W = 01010`, `S = 022042144221111`, `F = 142314440142441`, and
`D = 34011002302020`. These are residue lists, including a high at
each digit zero.

For arbitrary natural numbers `n,m`, [increase](../../../Rule30/BobbinSeamSwitch.lean)
proves the following transition from write residue zero back to zero.

```text
W^n S 0^m F   →   ten sweeps and three pops   →   W^(n+m) D
```

For the literal four cases the bank cut has exactly `W^(a+b) D`.
This addition consumes the initial controller. The theorem supplies
no automatic reload of that controller.

## What grows

On both equal inputs, the queue has write residue four and no pending one
of residue three at command 1913. This property persists. A high at phase
four therefore appends `00110` with high children of phases one and two.
The second child has a high child at phase zero, which has a high child
at phase four. The first child continues to produce a single phase-one
descendant forever.

The [network](../../../Rule30/BobbinSeamNetwork.lean) follows this process
from command 1964 on input 00 and 1914 on input 11. Those cuts have 18
and 2 pending ones. Each return through phases 4, 2, 0 adds at least one
pending one. Each return also starts a new phase-one lineage. At every
launch after the first `m` returns, at least one distinct descendant of
each of those `m` lineages is present together. Parent and offset are
unique. The lag to the next child is at least the initial high count plus
the number of returns. At command 12000 the replay finds 77 and 53 pending
ones respectively. The proof extends beyond any replay limit.

These lines all carry high values. Their number is unbounded. They do not
supply independently programmable bits or a variable-operand controller.

## Physical statements and their limits

At an authentic launch `i`, [Hinge.canonical](../../../Rule30/BobbinHingeOrbit.lean)
identifies the moving row with a clock at age
`2^i (2 body(tape) + 5)`, where `body([]) = 0` and
`body(d :: w) = 1 + d + 2 body(w)`.
A bit at queue offset `k` has a [tap](../../../Rule30/BobbinSeamTap.lean)
of rank `i+1+k`. The raw cell is the bit XOR a mask determined by the
board, the index and the preceding queue prefix. Higher ranks lie farther west in
physical position. This is a moving code with a prefix-dependent readout.

* **Readback.** At launch `i+k` the head uses the very same rank. Its
  physical address is one cell farther east per elapsed Rule 30 tick.
  A [single-cell flip](../../../Rule30/BobbinSeamWire.lean) at launch `i`
  leaves every earlier scheduled head cell unchanged, reverses this one,
  and rules out every parse with the original head there. This also holds
  for newborn symbols and for each of the simultaneously pending descendants.
  The altered state need not parse as a valid alternative computation.
* **A raw change.** Compare a moving row with the end of a launch interval.
  For each candidate appendant cell the two can agree everywhere strictly
  east of the tap and differ at it, with the earlier row strictly inside
  that interval, exactly when the source head is high. The exact
  [period theorem](../../../Rule30/BobbinSeamAll.lean) explains why.
  At any positive rank `r`, eastern agreement occurs for precisely the
  multiples of `P·2^r` physical ticks, where `P` is the board rate.
  At one such period the tap flips. This works for every starting tick,
  even between clock ticks. The existence of the change in the interval
  therefore depends only on its duration.
* **Fixed detector.** [contact](../../../Rule30/BobbinSeamResult.lean)
  links the actual XOR birth to the raw pin at launch 1913 and the later
  crossing. One flip at birth reverses the crossing cell. A **separate**
  flip at the crossing suppresses every alarm. No result here asserts that
  the birth flip suppresses the alarm. On the unmodified run a distinct
  physical guard evaluates XOR on the inputs. The fixed 01 detector fires
  after exhaustion for unequal inputs and stays quiet forever for equal
  inputs. Queue launches, the guard and that detector share the same
  Rule 30 orbit.

The binary reader's [wait](../../../Rule30/CompassQueueBinaryClock.lean)
uses a decoded tape to select the next launch. A pulse test inside that
interval inherits this choice. The raw transport theorem concerns the
original observation dates. It leaves open autonomous selection of later
operations by a changed cell, direct use of the growing lineages by the
alarm and universality of the five-rule program.
