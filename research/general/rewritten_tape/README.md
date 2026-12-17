# Two writes on the same pair of rays

One Rule 30 trajectory loads a destination, writes its high bit, then
uses that result to write its low bit. A NAND of the two results
launches the next round on an independently preloaded destination.
The initial row depends on an arbitrary finite list of destination
pairs and one initial sender bit. Every row in the family uses the
same period-2961 left background in the same phase and zeros beyond
site 5 on the right.

## One round

Read the packet `U111V1` as the pair `(U,V)`. The low data bit is the
first cell and the high data bit is the fifth. A round starts at a
sender packet `(0,V)`. Write `D = B xor V` and `C = A xor D`.

| Local tick | Physical site of first cell | Ray of first cell | Packet |
| ---: | ---: | ---: | --- |
| 0 | 0 | 0 | Sender `(0,V)` |
| 27 | −32 | −59 | Preload `(A,B)` |
| 35 | −24 | −59 | First write `(A,D)` |
| 43 | −16 | −59 | Second write `(C,D)` |
| 70 | −35 | −105 | Next sender `(0,NAND(C,D))` |

A ray is the physical site minus the tick. The two destination bits
are on the same rays −59 and −55 at all three readings. For round
`k`, add `70k` to the local tick, subtract `35k` from the physical
site, and subtract `105k` from the ray. The sender's first three
intermediates occur at physical sites 5, 4 and 3 on ticks 1, 2 and 3.
The last of these is the value used by the high write.

At the next sender the entire half-line strictly to its left in
the moving frame equals the compiled row of the remaining list.
This is the induction invariant `Double.Ready`. The proof checks
seven optional diagnostic flips. Flipping any of the three sender
intermediates changes the bit delivered to the first write. Both data
bits can also be flipped independently at the first and second writes.
The outgoing NAND uses the actual high bit at tick 35 and the actual
low bit at tick 43. Flipping only the high copy at tick 43 has no
effect on this NAND. The unread half-line is restored for every
combination of flips. With no flips every step is ordinary Rule 30.

## Replay

Run from the project directory.

```sh
python3 -m research rewritten_tape 0 01 01 00 11
python3 -m research rewritten_tape 0 01 01 00 11 --flips 0000010
python3 -m research rewritten_tape 0 01 01 00 11 --flips 0000001
python3 -m research rewritten_tape 1 00 01 11 10 --first
python3 -m unittest discover -s tests -p test_rewritten_tape.py
```

The first command reports a first destination of `(0,1)` and a second
write of `(1,1)`, giving the next sender 0. The second command flips
the low bit at tick 43. The next sender is now 1 and changes the
following destination's high write. The third command flips only the
copy. The last replay chooses the preloads to produce prescribed
first writes. Diagnostic flags follow chronological order, low then
high at each pair of simultaneous sites. The three sender columns
show bits immediately before their optional flips. The two writes
show packets after their optional flips.

The replay inverts each 70-tick command once during seed construction.
The simulation then evolves a single packed integer. The function
`seed` returns the full patch with both tails. The ordinary display
uses `window`, since sites further left cannot affect these readings.
The tests compare with an independent scalar Rule 30 cone, check
all 128 diagnostic masks for each input triple, and compare the
remaining left field after each round against its prescribed value.

## Simultaneous readings

The Lean proofs also give a second construction with all first writes
visible on one row, all second writes on the row eight ticks later,
and the outgoing NAND packets another 27 ticks later. Start at slot
0. From slot `s` put the next address at
`s + 2^(6 + 105*(s+1))`. Fill intervening slots with `(0,1)`, whose
complete operation preserves the sender. On a blank right tail each
finite strip ending at site 5 returns in the moving frame after a
power of two ticks. The slot differences are chosen to recover all
earlier strips when the latest address is reached.

For any desired first-write sequence, choose each preload
`(A,D xor V)` using the current sender. Every pair on that first row
is independently selectable. Eight ticks later each has changed to
`(A xor D,D)`. The diagnostic theorem permits independent changes to
all addressed data bits together on either or both of those rows and
still predicts all the outgoing NAND packets. These simultaneous
changes test local data dependence. They do not retroactively change
the senders used to prepare the first row.

The first gap alone is `2^111` rounds. The Python replay runs the
ordinary adjacent rounds. The widely spaced simultaneous construction
is verified by induction in Lean.

## Proof index

All names below are under `Rule30.PhaseReader.Memory.Route.Double`.

| Module in `Rule30.Crossing` | Result |
| --- | --- |
| `Reload` | `delivered` certifies the full first packet and the guard around it |
| `Rewrite` | `Mark.next` proves the in-place low write and `finish_gate` the NAND |
| `TwoLinks` | `restored` protects the entire unread tape under all seven flips |
| `RewriteTape` | `fixed_tails` bounds the exceptional interval for every finite input |
| `RewritePass` | `physical`, `Ready.diagnostic`, `reached` and `ongoing` prove the physical readings, handoffs, and terminal clock |
| `RewriteSpacing` | `timing` recovers each earlier strip at later slots |
| `RewriteImage` | `synchronized` and `arbitrary` align the whole addressed array |
| `RewriteChecks` | `concurrent` checks both simultaneous intervention masks |

A single bit passes between successive rounds. The proof gives two
writes per supplied pair. It leaves open how to reuse the resulting
array for arbitrarily many further computations or to allocate new
independent destinations during a run.
