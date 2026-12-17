# A computed choice that persists indefinitely

A short Rule 30 seed routes two input bits to a changing pair of
sites. One site is selected and toggles every four ticks. The other
keeps its value at every visit. With one fixed periodic background
this continues forever. With a second fixed background a finite
program can test the routed bit and use the selector as its next
operand. All runs watch 01 at sites 0 and 1 on every tick.

    python3 -m research watch_banks 0 1 --steady
    python3 -m research watch_banks 1 0 --steady
    python3 -m research watch_banks 0 0 --ops '1?'
    python3 -m research watch_banks 1 1 --ops '1?' --computed

## The 17-bit template

The word begins at site 2 with its low bit first. Use

    0x10609 | (a << 12) | (b << 14) | (extra << 60)

Sites 14 and 16 hold a and b. These are the only cells that depend
on the operands. Sites 3, 7 and 8 all begin at zero. Any finite extra
data can occupy the region starting at site 62.

Write q for a XOR b and m for NOT a. All four pairs (q,m) occur.
After ten ordinary passes the output is as follows.

| Tick for any n ≥ 0 | Site 3 | Site 7 | Site 8 |
| --- | --- | --- | --- |
| 41 + 8n | m OR NOT q | m | NOT m OR NOT q |
| 45 + 8n | m OR q | m | NOT m OR q |

The selector at site 7 chooses site 3 when it is zero and site 8
when it is one. At the two visits in each cycle the selected site
holds NOT q and q, respectively. The other site holds one at both
visits. No claims about the intervening ticks are needed.

With the period-seven left background in [Watched](../../general/watched/README.md),
this table holds on **one infinite orbit**. The detector is silent
forever. The unmodified 17-bit word has its farthest one at site
18 initially and site 58 + 8n at tick 40 + 8n. The display length
in `--steady` is only a viewing limit.

## The same right word with a conditional exit

The finite version uses the [period-155 background](../program/README.md)
on the left. At the start, encode ten ordinary passes, n pairs of
additional passes and a fixed test sequence. No external signal is
needed during execution. The time of the test is T = 40 + 8n.

* If q is one, the first report is at T + 26.
* If q is zero, the other computed bit m becomes the live accumulator
  at T + 50. All later instructions are ready to run, including NAND
  writes and further tests.

For five pairs and the program `1?`, input 00 reaches tick 130
with accumulator one. The NAND writes zero at tick 230 and the
detector remains silent forever. Input 11 reaches tick 130 with
accumulator zero. The NAND writes one at tick 230 and the first
report occurs at 231. Either unequal input pair reports at tick 106
before that NAND can execute. A multiple of five pairs preserves the
absolute phase of the left background.

There is also a family of sixteen predicates. `--gate g` takes
bit q + 2m of g. A positive test gives its first report between
T + 1 and T + 32, at a fixed offset for each opcode. A negative
test clears the accumulator and resumes at T + 100. With just the
implicit final probe, a negative test means permanent silence.

## Connection to the two-slot decoder

With `--computed`, begin with any right word. The first
[two-slot decoder](../dual/README.md) delivers q at site 2 and m at
site 10 at tick 5600. A 400-tick block sends the actual pair to
the same recurrent representation as the small template. The same
table and both tests apply with 5960 added to the times. With
five extra pairs and input 11, `1?` now reports at tick 6191.
The initial right word in this mode is the entire `--extra` value.

## A persistent single-cell change

    python3 -m research watch_banks 0 0 --steady --flip
    python3 -m research watch_banks 0 0 --ops '-'
    python3 -m research watch_banks 0 0 --ops '-' --flip

For input 00, complement just site 8 at a visit 41 + 8n in a
diagnostic copy. At that visit and on **every** subsequent return
eight ticks apart, site 8 is zero in the copy and one in the
original. The selector at site 7 remains one on both. In the
finite-controller experiment, changing site 8 at tick 41 makes
the later test report after any positive number of pairs. The
unedited execution with a clear after the transfer stays silent
forever. For five pairs the changed copy first reports at tick 106.

## Theorems and limits

Import `Rule30.WatchRetention` and open
`Rule30.Watched.Control.Store.Banks`.

* `Tagged.step`, `Tagged.snapshot` and `Tagged.delay` prove the
  four-state invariant. Thirty low prefixes form the shallow family
  and 26 the deep family. All data above each prefix are arbitrary.
* `during`, `decide_slots`, `rewrite`, `schedule` and `aligned`
  connect both computed cells to all scheduled cycles and later code.
* `Patch.active`, `Patch.growth` and `Patch.silent` cover the
  infinite period-seven seed. `Patch.reverse` proves the persistent
  single-cell diagnostic.
* `Patch.release`, `Patch.run_ops`, `Patch.aligned`,
  `Patch.conditional` and `Patch.decision_changes` cover the
  finite controller. `result_at` and `verdict_at` apply arbitrary
  predicates after the two-slot decoder.

The recurring selector stays fixed in this construction. In runs
with an exit, the number of update pairs comes from the finite
patch. The growing suffix can retain arbitrary data, but these
proofs do not show repeated selection of new addresses by an
unbounded computation.
