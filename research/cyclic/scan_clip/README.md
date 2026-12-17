# Two pending appends on the same stationary sites

Two consecutive Rule 30 writes can each be changed at a **single cell**.
After both commits, their values coexist on the same row. They survive
arbitrarily many intervening blocks and become the next two live inputs
in FIFO order. Either or both stored values can be changed again during
the wait. None of the ordinary runs uses edits.

## Source and orbit

The cyclic tag appendants are `(010, 100, 001)`. Use one-hot blocks
`B(0) = 100`, `B(1) = 010` and `I = 001`. Three source steps delete a
block. Exactly one step appends a word. A block `B(a)` appends
`B(!a)`, and `I` appends a new `I`. This is an exact calculation with
`CTS.next` in [Clip.triple](../../../Rule30/CyclicScanClipWord.lean).

Start from `B(a) B(b) I^m` for any `m ≥ 0`. Put `n = m + 2`.
The western program is common to all four pairs. Its two active visits
and `m` idle visits repeat forever. Each visit takes 13,172 ticks.
`Clip.common` gives a common ultimately periodic west. The initial
[Trio](../scan_twin/README.md) station holds `(b XOR !a, a)` at sites
`(10,6)`. All sites at 11 and above are free. Ordinary observation uses
the same cells for every visit, including the idle visits.

For visit `j`, let `T = 13172 j`. Coordinates below list site first.

| Quantity | Cells in order |
|---|---|
| Current three source bits | (3, T+6), (2, T+8), (−4, T+8) |
| Generated payload in an active visit | (0, T+10) |
| Two committed bits | (+1, T+17), (−3, T+17) |
| Complete appended word | (−41, T+93), (−39, T+93), (−45, T+93) |

[Clip.literal](../../../Rule30/CyclicScanClipFIFO.lean) proves that at source step
`3j` the tape is the measured head followed by some `s`, and at step
`3j+3` it is `s` followed by the complete measured append. The head at
visit `j+n` equals the append at `j`. This holds at every visit of the
same unedited orbit.

## The two physical causes

At the start of any pass, set site 0 at offsets 10 and 13,182 to any
`u` and `v`. Both are actual payload positions, before their respective
commits. [Clip.fifo](../../../Rule30/CyclicScanClipFIFO.lean) proves the two
complete words subsequently displayed are `B(u)`, `B(v)`. Neither
original head changes. The next `m` heads and appends stay `001`.
The following two heads are exactly those displayed words, and each
controls the next append. The same western continuation is retained.

[Clip.simultaneous](../../../Rule30/CyclicScanClipDelay.lean) locates both pending
values together at tick 13,189 relative to the pass start. The cells
`(+1,−3)` are `(u,v)`. At every intervening idle commitment the very
same sites contain `(!v,!u)`. [Clip.reassign](../../../Rule30/CyclicScanClipDelay.lean)
allows replacing either or both there. No other sites change. This
second experiment isolates the physical memory from the earlier writes.

With `m = 2` and input `01`, the starting tape is `100 010 001 001`.
The following are the results of changing only the two generated sites.
The table gives the completed words on single rows at ticks 93 and
13,265. They return in the indicated order at visits 4 and 5.

| Sites toggled | First append | Second append | Bank at tick 13,189 | Heads at visits 4, 5 |
|---|---|---|---|---|
| Neither | 010 | 100 | 10 | 010, 100 |
| First | 100 | 100 | 00 | 100, 100 |
| Second | 010 | 010 | 11 | 010, 010 |
| Both | 100 | 010 | 01 | 100, 010 |

## Construction and replay

The 17-tick contacts use commands 17216775 and 4232260. A direct light
cone calculation proves the tick-ten write through every eastern
continuation. On active visits the committed pair is `(b,!a)`, or
`(b,u)` after assignment. Two identical five-state keys restore this
pair before one of the next two command words exposes the whole append.
The keys are `00342` for live blocks and `00223` for idle blocks.
The [Shuttle](../scan_shuttle/README.md) return now flies 104 sites east
to account for the nine extra sites consumed at the contact.

```sh
lake build Rule30.CyclicScanClipPatch
make orbit_fast preload_fast
python3 -m research cyclic_scan_clip 2 01
python3 -m research cyclic_scan_clip 2 01 --flip 0:write --flip 1:write
python3 -m research cyclic_scan_clip 2 01 --flip 2:low
python3 -m unittest discover -s tests -p test_cyclic_scan_clip.py -v
```

The raw replay runs one finite Rule 30 patch per experiment. It checks
the station, contact, intervening packet commands, full append, Holly
departure and arrival, and the final station. The `pin` and `bank`
columns show the values before any flip on that tick. The `pending`
column is the logical pair after the corresponding visit. The source
simulation checks the samples and supplies nothing to the automaton.
`Clip.finite` justifies the finite board for the unedited displays.

There are exactly **two independently writable payloads**. Every
intervening block is identical and its position is part of the fixed
program. This is an unbounded delay and a repeated physical return.
It gives neither an unbounded bank of independently writable symbols
nor a halting case or universality.
