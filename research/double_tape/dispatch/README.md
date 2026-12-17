# From a two-counter reply to recurring physical writes

`Rule30.DoubleTapeDispatchCounter` connects the guarded five-state endpoint to
two arithmetic registers. A single fixed site supplies both the branch and
the clock. The same Rule 30 evolution performs the writes, and changing one
physical carry cell reverses the selected register indefinitely.

The namespace below is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch`.

## Which computation is reported?

* `Counter.bounded` takes an arbitrary instruction table, initial two-counter
  state and horizon `h`. It uses the literal checker in `Two.Reach.Fast.script`.
  The reported bit is one exactly when the table halts by step `h`.
* `Counter.cutoff` removes the horizon assumption given a proved cutoff.
  `Counter.four` supplies one for **every four-label table and arbitrary
  natural inputs**, using `Column.Path.Height.four` at
  `40 * (max x y + 1)` steps.
* `Counter.finite` bounds both the patch width and reply time by
  `11600 + 468 * (2*(m+1)+5) * Reach.Pool.cap m h` for `m+1` labels.
  The left tail has fixed period 4064. The right tail is all zero.
* `Code.execute` also accepts an arbitrary finite sequence of guarded
  binary decrements, followed by any live five-state device. A predicate of
  the resulting physical state controls a base-four decrement of an arbitrary
  natural number `b`. The branch `q` is its final borrow, meaning the
  predicate holds and `b = 0`. `Code.physical` gives the translation of
  this entire computation into the installed row. For the literal checker
  the predicate is state zero and `b = 0`.

The earlier geometric input is also supported. In `machine`, given markers
`n ≤ m`, the branch is one exactly when `n = m` and `b = 0`.

## Locating the registers

Read site zero until the first temporal word `0011101110`. The next tick
is the reply `q`. Six ticks after the reply, opening zero occurs. Opening
`k` follows another `8*k` ticks later. `Code.locked` and `Live.positions`
give the following addresses, in physical coordinates. Subtract `8*k`
from every entry. A bar means complement the cell when reading it.

| Relative tick | Field | A | B |
| --- | --- | --- | --- |
| 0 | Enable | 255 | ¬270 |
| 0 | Register | 269 | ¬282 |
| 8 | Next register | 261 | ¬274 |
| 19 | Carry | 250 | ¬279 |
| 28 | Carry copy | ¬241 | ¬254 |

In normal operation the enables are `(!q, q)`. The selected register
alternates and the idle register stays zero. The next register and carry
are the sum and carry of the current bit and enable. Therefore any two
consecutive B readings OR to `q`, and any two A readings OR to `!q`.
`Counter.Reports` proves these tests at **every** opening. There is no
assumption about later occurrences of the temporal word.

## Why the gates recur

An infinite sequence of zero digits leaves the same raw borrow at its
moving edge. This edge moves eight sites left every eight ticks.
At each such step, the low 305 bits advance by evolving
`4882 | (old << 16)` for eight ticks. `pattern` checks four candidate
packets, indexed by the borrow `q` and one bit of phase `p`.

The two-step update forces each additional bit from its predecessors
except at index 275 on the A branch or 288 on the B branch. At that
one index, choose the phase from the actual cell. Induction in `fill`
then gives `ready` after at most 608 steps, independently of all higher
material. Each further step reverses the phase. The registers are read
seven ticks into each step.

To install this on fixed tails, `Seam.restore` works backwards in blocks
of eight ticks. The locations of eight `010` peaks force each successive
inverse. There are 31 chains of peaks per exterior period, with 248
positions checked in Lean. For a computation padded to `8*r` ticks the
compiler takes the least multiple `d` of 508 at least `18*r + 608`.
The tag begins at `8*d - 9`. The entire site-zero trace through `8*d`
agrees with the reference for that delay, before the actual borrow
arrives at `8*d + 1` (`Code.answer`).

## Causal tests

These interventions compare two ordinary Rule 30 continuations from
rows differing only at the specified cells.

* `Live.dual` and `Written.arithmetic` check all four settings `(u,v)`
  of the two enables. `Live.return` gives the complete live controller
  again 64 ticks later with phase
  `(u XOR q) AND (p OR (q AND NOT v))`.
* `Live.cross` applies when B holds one. Changing only enable A changes
  the next A bit and leaves the next B bit and immediate B carry intact.
  From tick 64 onward every B bit and B carry differs.
* `deck.reverse` changes just the selected stored bit. That register has
  the opposite phase at every subsequent opening.
* `Live.copy` checks that complementary enables copy both carries to
  the sites above. `Live.feedback` flips the selected copy at tick 28.
  From tick 32 onward every selected register reading differs. Every
  selected carry copy from the intervention onward also differs.

The autonomous cycle has one fixed branch and one alternating phase.
The one-cell changes diagnose its causal paths. The two recurring
registers hold bits. General unbounded two-counter execution with a
changing program counter remains open.

## Replay

```sh
lake build Rule30.DoubleTapeDispatchCounter
python3 -B -m unittest discover -s tests -p 'test_double_tape_dispatch.py' -v
python3 -B -m research double_tape_dispatch 0
python3 -B -m research double_tape_dispatch 1
```

The two examples run the same decrement-or-halt table with horizon one.
Both reply at tick 65025. Input zero selects B, and input one selects A.
Python reconstructs the patch and runs the ordinary local rule at every
tick of one finite light cone, including all earlier readings at site zero.
