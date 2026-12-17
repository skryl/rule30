# A physical four-entry program beside a moving queue

At every recognized launch, Rule 30 selects one of four arbitrary
binary strings. It displays the selected string, a termination signal,
two binary return counts and a marked-instruction signal. A zero head
or an empty queue disables every program output. Each output is the
actual choice between holding and complementing a physical bit on
the next tick. Every program and input uses the same two backgrounds.

A single moving observer works for all these programs. **It receives
no program, table dimensions, input, phase, marked index, list of
launches or halting deadline.** It still has to find launches, count
returns and compare bands of unbounded width. No proof turns these
observations into a fixed pattern occurring anywhere in spacetime.
There is also no universality claim for the four-entry source class.

## A write followed by a read

```sh
make orbit_fast
python3 -m research watch_head_rom
python3 -m research watch_head_rom --word 11 --steps 1
python3 -m unittest discover -s tests -p test_watch_head_rom.py
lake build Rule30.WatchHeadRomTrial
```

The default program has first entry `1` and three empty entries.
The initial queue is `1` and the first instruction is marked.

| Tick | Queue | Observation |
|---:|---|---|
| 0 | 1 | Raw one line high. The selected appendant is 1 and the fresh count is 458. |
| 224 | empty after pop | Start counting returns to the band at slot 1. |
| 469216 | 1 | The appended one is the next head. Phase 1 issues an empty appendant. |
| 476384 | empty | The recognized queue has stopped. |

The intermediate empty signal illustrates why scanning for that
bit without a launch criterion would give false positives.

The second example starts from `11`. Its first pop ends at tick
736. At tick 7904 a first clearance identifies the terminal.
The same output word `1` now uses the other count, 14640.
The write finishes at tick 14992096 with queue `11`. The old
surviving bit and the corresponding physical band have returned.

## What actually selects the program

Ray `j` at time `t` means physical site `j+t`. The update in
these coordinates is

```text
x[j] ← x[j] XOR (x[j+1] OR x[j+2]).
```

The seed has zeros to the left of 0. Its first 479 sites are a
29-site transition and one copy of a 450-site travelling word.
Next come the program tiles and the archive tiles. Each is 402
sites wide. The right exterior repeats the travelling word forever.
The [Lean constants](../../../Rule30/WatchHeadRom.lean) are packed with the
lowest site at the least significant bit.

Every tile returns in 15 ticks. Its first 60 sites agree with
the travelling word, so arbitrary neighboring tiles are allowed.
The transition returns in 30 ticks. Throughout, ray 0 alternates
and the OR of rays 0 and 1 is always high. All rays through 0
therefore follow the same growing register as the alternating
source of the [thirteen-phase clock](../pilot/README.md).

To find the tiles, take the time columns A and Y on a ray, with
Y the OR of that ray and the next. For a periodic column of even
Y parity choose the initial bit of the lower ray X. Its subsequent
values are successive prefix XORs of Y with that bit. The new
pair is X and X OR A. In period 15 the pair `5541, 6119`, with
time zero at the low bit, belongs to a component of 495 such
pairs. Paths of fixed length from and back to this pair give
sixteen tile words. The proof checks the resulting finite cones
directly and establishes recurrence for arbitrary concatenations.

One strobe is 32 ticks. Write `live s` for the moving row at seed
time `32s+1`. At launches the installation guarantees exactly
seven possible residues of s modulo 15.

| Queue head | Instruction phase | Residue | Raw high line |
|---|---|---:|---:|
| empty | any | 0 | 12 |
| 0 | even | 10 | 14 |
| 0 | odd | 5 | 14 |
| 1 | 0 | 8 | 202 |
| 1 | 1 | 1 | 202 |
| 1 | 2 | 2 | 202 |
| 1 | 3 | 4 | 202 |

For tile i the output target is ray `711+402i`. Its two neighbors
to the right are both zero exactly for a hold. For head one, the
hold decision is bit j of the four-bit tile code at phase j.
All sixteen assignments are possible independently at every
tile. For head zero or empty every program target flips.

The first tile holds exactly on a marked one. Then each column
uses five tiles. These emit the continuation bit, one bit of each
count, the presence of an appendant symbol and its value. The
first absent column ends the selected instruction, even when
another entry is much longer. The upper program resets without
any intervention. Its choices do not feed into the lower drive.

## Queue and first clearances

Let B be the little-endian base-32 code of the word.

```text
B([])       = 14
B(b :: w)   = digit(b, head(w)) + 32 B(w)
launch(j,w) = 32^j (B(w)+1)
```

Here j counts executed commands. Its residue modulo 4 is the
program phase. The lookahead digits are

| Current bit | Last symbol | Followed by 0 | Followed by 1 |
|---:|---:|---:|---:|
| 0 | 26 | 6 | 10 |
| 1 | 24 | 4 | 8 |

The data bit at address `5(j+i)+1` of the launch rank is the
complement of symbol i. The other bits give the head residues
in the table above. One pop and any subsequent extension leave
the addresses of all surviving symbols unchanged.

Use the alternating board's tap at index `5k`. The band strictly
above that tap through ray −2 clears at exactly the multiples
of `32^k` strobes. It has period exactly `32^k` from any phase.
The first tapped one below a clear band identifies the head
address. The first subsequent clearance at the next address
produces the complete row for the remaining suffix.

**The terminal can be found without stepping through the suffix.**
Suppose the remaining word w is nonempty and starts at j. Among
initially nonclear bands there is just one address k whose first
clearance lights raw ray 12. It is `k=j+length(w)`. Each smaller
candidate lands on a nonempty suffix. Each larger one lands at
rank `32^k`, where ray 12 is low. All these tests start from
the same post-pop row.

For a nonempty selected appendant v, two possible counts were
already issued at launch.

| Surviving suffix | Slot for returns | Number of returns |
|---|---:|---:|
| Empty | j | B(v) − 14 |
| Nonempty | k − 1 | B(0 :: v) − 474 |

The nonempty case does not need the value of the old final bit.
Changing its successor adjusts either digit by the same amount.
The count is divisible by four. Even the low two bits of that
final digit are preserved, along with every lower position of
the physical band through the final symbol's data tap. The
observer counts returns starting at the post-pop row. The terminal
hit occurs within the first 32 return intervals. For an empty
appendant there is no write.

## Installation and separation of inputs

The complete initial row is `live (launch(0,input))`. At seed
time t, the blank left exterior extends up to ray −2t. On the
right, the period rotates by 30 sites per tick. Extending the
patch past the last tile by `(420t) mod 450` cells fixes the
right exterior independently of the program and input.

An archive after the program contains one tile per original input
bit and a terminator. On every 30-tick reset, cells 150 and 151 of
each archive tile contain presence and data. At one-head launches
the archive gates report presence in phase zero and the saved bit
in the other phases.

Two distinct inputs for a fixed program cannot have equal whole
rows at any times, even allowing an arbitrary relative translation.
The highest ray differing from its value 15 ticks later is always
17. This fixes the spatial alignment. The left edge fixes the total
time from the seed, and the next reset then exposes the archive.

This separation is limited. The archive is isolated from the
lower register. For the same program every lower trajectory is
still a time shift of one reference trajectory. A fixed finite
pattern confined to the lower part cannot recover the archive.
A pattern touching the upper part can see only a bounded depth
of the lower register. The exact halting equivalences below use
a restarted moving test with growing comparisons.

## Verification

The entry point [WatchHeadRomTrial](../../../Rule30/WatchHeadRomTrial.lean)
imports all 21 modules. Main results in `Rule30.HeadRom` include

* [Reset](../../../Rule30/WatchHeadRomReset.lean) and [drive](../../../Rule30/WatchHeadRomDrive.lean)
  for the complete upper circuit and its all-time lower drive.
* [Signals](../../../Rule30/WatchHeadRomSignals.lean), [program](../../../Rule30/WatchHeadRomProgram.lean)
  and [reader](../../../Rule30/WatchHeadRomReader.lean) for parallel output
  choices, arbitrary payloads and the two binary counts.
* [Terminal](../../../Rule30/WatchHeadRomTerminal.lean), [write](../../../Rule30/WatchHeadRomWrite.lean)
  and [memory](../../../Rule30/WatchHeadRomMemory.lean) for address uniqueness,
  restoration and survival of the data bits.
* [Machine](../../../Rule30/WatchHeadRomMachine.lean) for `disjoint`, `init`,
  `controls` and `nextState`. [Trial](../../../Rule30/WatchHeadRomTrial.lean)
  proves `marked` and `emptyTape` against a total Boolean observer.
  The trial time is the proposed elapsed time, with no global bound.

The [independent replay](watch_head_rom.py) builds the full initial
patch. Its Python reader observes a moving strip. The native check
uses physical Rule 30 light cones in chunks, retaining the right
period and the whole observed strip between chunks. AVX-512
verified the two examples above. The [tests](../../../tests/python/watch_head/test_watch_head_rom.py)
also check all sixteen choices, arbitrary-length outputs and the
archive bits. The `panel` helper constructs only the upper section
for residue checks at large ranks.
