# What a diagonal scan can remember

Suppose each logical bit occupies a fixed number of digits on a
[diagonal tape](../../../Rule30/Diagonal.lean). Can a scan add one by toggling as it
goes and handing a carry to the next bit? There are two obstructions.

* A scan with two commands, hold and toggle, must derive its next
  command from the **new** bit alone. This rules out carry and borrow.
* Even with arbitrary control, a single word can force many passes.
  For a block width of three digits, incrementing the little-endian word
  `11111000000` in place takes at least 13 passes.

Both statements concern a particular layout. They allow no hidden
data inside a symbol. A variable-length scan, extra tracks, a
different phase or another direction of travel can change the problem.

## A local inverse

A digit is an ordered pair of Rule 30 bits. In pass n, digit i occupies
sites n−i−1 and n−i at tick n+i. To scan forward, start with a command,
permute each digit and take the next command from the digit just written.

| Incoming command | New digit from old digit x, modulo four |
| --- | --- |
| 0 | −x |
| 1 | x + 1 |
| 2 | 3 − x |

A new digit y gives command min(y,2). The incoming command at digit i
can therefore be read from new digit i−1 for i positive. Undoing a pass
needs at most two adjacent new digits. Undoing k passes at position i
needs only the new digits i−k through i when i ≥ k. The keys supplied
at the left boundary play no part in this recovery.

In particular, if two output intervals match, delete their first k
digits. The old digits underlying what remains agree. This works at
two different positions in a single word, and also between two words
using different keys for the same number of passes.

## The one-word test

Let each bit have a distinct code of width w. Compare two runs of n+1
bits on the same tape. Before incrementing, one run is all ones and
the other all zeros. After incrementing, both are all zeros. A single
bit between the runs absorbs the carry.

```text
low bits first     first run    middle    second run
before              11111         0         00000
after               00000         1         00000
```

If k ≤ nw, the last full block of each new run is far enough from the
start to recover the same old block at both positions. The old bits
differ, a contradiction. Thus **k ≥ nw+1**. This holds even if the
controller chooses k and every boundary key after inspecting the
entire input. A pass here is one diagonal transformation. It is not a
global clock tick for the whole word.

## Commands at block boundaries

For a fixed number k of passes, consider a finite alphabet of data and
a set of commands. From a command and a **new** symbol, specify the old
symbol and the command to send to the next block. Require one physical
realization on all such finite chains. The suffix after the chain may
be arbitrary on output. Each command must act injectively on symbols
in the reverse direction, since the same old block cannot have two
different new values for a fixed command.

If the commands have distinct actions on data, any sequence of new
symbols covering at least k digits resets the incoming command.
Otherwise some choice of the next new symbol would recover two
different old symbols at a position where recovery is already local.

For just two commands with distinct actions, even a **single** new
symbol resets the command. Fix the symbol. If its next-command map
were nonconstant it would permute the commands, so repeating this
symbol any number of times would preserve their difference.
This contradicts reset.

With two data symbols the only permutations are hold and toggle.
Number the commands 0 and 1 in that order. For old bit x and command
q, the new bit is x XOR q. The only remaining candidates for the
outgoing signal are a constant, XOR and its complement. These are
necessary conditions. They do not assert that every candidate has a
physical implementation.

For carry, the two cases (q,x) = (0,0) and (1,1) both write zero,
yet q AND x differs. For borrow, (0,1) and (1,0) both write one,
yet q AND NOT x differs. Neither operation fits this layout. The
[existing adder](../ring_scan/README.md) uses a sequence of programmed scans.

## Verification

* [DiagonalBlocks](../../../Rule30/DiagonalBlocks.lean) proves inverse locality,
  injectivity and forgetting on finite encoded chains.
* [DiagonalBinary](../../../Rule30/DiagonalBinary.lean) proves command reset,
  classifies binary operations and excludes both carry and borrow.
* [DiagonalDelay](../../../Rule30/DiagonalDelay.lean) proves the one-word lower
  bound without assuming a finite-state controller.
* [DiagonalCell](../../../Rule30/DiagonalCell.lean) checks that the original
  four-symbol, three-command scan realizes the block interface.

```sh
lake build Rule30.DiagonalCell
python3 -m unittest discover -s tests -p test_diagonal_blocks.py
```

The tests also compare the forward and inverse tables with ordinary
Rule 30 and exhaust the possible next-command maps on two bits.
