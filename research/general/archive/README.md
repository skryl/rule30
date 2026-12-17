# Growing storage and physical counter feedback

## Arbitrarily many copies in one row

Use the [two-copy seed](../counter/README.md) for an arbitrary n-bit word. Write
W for the width of its physical encoding. Both tails are blank. Define
T₀ = 0 and Tᵢ₊₁ = Tᵢ + 2^(W+3Tᵢ). At tick Tₖ there are **k+1 simultaneous
literal copies** of the entire W-cell patch, one starting at Tₖ−2Tᵢ for
each i from 0 through k. All these windows are disjoint. The schedule
uses only the word length.

In the frame x−t a sufficiently long power-of-two wait restores the
whole region starting at −3Tᵢ. This keeps every previous copy and its
guard. The counter on the left edge completes a whole number of cycles
and creates a fresh copy farther left. Each copy has Tᵢ blank cells to
its left. It can therefore run the same left-moving computation for at
least Tᵢ/2 ticks. For any finite number of copies and any finite duration,
all those computations coexist on one orbit.

The invariant also handles diagnostic edits. At a checkpoint, change
one physical bit of an older window. At **all** subsequent checkpoints
it stays changed and the live register still creates fresh copies of
its original word. Whole old payloads can be independently replaced.
Replacing the live register with another valid word changes all newly
appended words and leaves prior windows intact. The ordinary evolution
copies the live word. The diagnostic replacements require an intervention.

* [Archive.lean](../../../Rule30/Archive.lean) proves `copy`, `disjoint` and `many`.
* [ArchiveMemory.lean](../../../Rule30/ArchiveMemory.lean) proves `Bank.step`,
  `Bank.load`, `Bank.grow`, `Bank.compute` and `Bank.survives`.

The general bound grows as a tower of powers. For a one-bit message
the replay checks shorter valid return times directly. Tick 68 already
has three disjoint copies of the four-cell encoding. The change example
replaces the live word after four ticks and advances 65,536 more ticks.

## How a lower word controls the next write

Now begin with just one 1. At digit n of the [left counter](../counter/README.md)
the preceding cell is always zero after setup. The one before it is a
raw source S. Each tick the digit becomes its previous value XOR S.

As the n lower digits run through every assignment, S has **odd weight**
in the truth table. The digit complements over the entire cycle, so an
odd number of pulses must have arrived. Lower assignments identify the
phase modulo the cycle and therefore identify S. In particular the full
mixed Boolean derivative of S is one. Every logical input is essential
and the degree is exactly n. These are bits of a valid counter code.
Changing a logical input can change several physical cells.

The next 2^n values of this single source recover the whole current
lower word. The known zero neighbor and the raw trace determine the
preceding diagonals by reversing the local equation. Any two different
lower words force a differing update of the high digit **with equal
previous targets** within two periods. Separately, if one raw settled
digit alone is flipped, every pair of sites at distance d and d+1
farther along the moving frame differs somewhere in every d+1 ticks.

* [RawCounter.lean](../../../Rule30/RawCounter.lean) proves `operating`, `full`
  and `depends`.
* [CounterTrace.lean](../../../Rule30/CounterTrace.lean) proves `decode_ok`,
  `responds` and the single-flip theorem `reaches`.
* [GrowingArchive.lean](../../../Rule30/GrowingArchive.lean) uses a separate
  schedule on that one-defect orbit. At checkpoint k the live prefix
  has k+1 logical bits. At the next checkpoint every old bit has made
  the prescribed update and a new one joins it. Theorems `expands` and
  `all_controls` give the physical control rule at every arity. At
  separate archive times every earlier window simultaneously returns
  and exhibits a full cycle (`displays`).

The widening counter has a fixed transition rule. These constructions
do not yet provide program-selected writes to the growing archive.

```sh
make clock_fast orbit_fast
python3 -m research archive 1
python3 -m research archive 0 --change 1
python3 -m research raw_counter 3
python3 -m research raw_counter 2 --distance 35 --ticks 80
lake build Rule30.GrowingArchive
python3 -m unittest discover -s tests -p 'test_archive.py'
```
