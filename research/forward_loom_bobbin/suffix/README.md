# Every Bobbin prefix retains the whole exhaustion problem

Take **any** finite prefix of [Bobbin's X/Y input](../fifo/README.md).
Appending a suitable suffix can reproduce **any** binary Bobbin tape.
After a number of full sweeps that depends only on the prefix, the
FIFO of one positions is exactly the target's starting FIFO. One
sweep later the entire binary tapes agree command by command, starting
from the end of the target's first sweep. The two runs either both
exhaust or both continue forever.

[Suffix.arbitraryTape](../../../Rule30/ForwardLoomBobbinSuffixInput.lean)
proves this for X/Y records with the final zero. [Suffix.reproduce](../../../Rule30/ForwardLoomBobbinSuffixRaw.lean)
proves the raw binary version. There one can also prescribe the final
length modulo five, regardless of the fixed prefix or target.
[Suffix.fixed](../../../Rule30/ForwardLoomBobbinSuffixErase.lean) gives the
corresponding result directly for a FIFO prefix and a fixed write
position.

## Why this matters for a physical sender

Every record prefix has both halting and nonhalting continuations.
For example, choose the empty tape or the repeating tape `001000`
as the target. A sender reading successively longer prefixes cannot
commit either an alarm or permanent silence while an arbitrary
suffix remains possible. For a general Rule 30 installation the
actual condition is causal. The decisive event must depend on cells
that distinguish such completions. An explicit end marker or
information about the length may allow that distinction.

The result concerns the five-rule source. It supplies no universal
source theorem and no physical alarm by itself.

## A suffix construction

A FIFO state consists of the write position q modulo five and a
list of residues marking ones. Each sweep consumes the current list
from left to right, producing a fresh list. Its child offsets are
the output when the entering write position is zero. Any other
entering value p adds p to every child, modulo five.

1. **Control the next sweep.** Append residue 3 to advance the
   write position by one without writing. Append residue 2 to
   write q+1 without advancing. Together they produce any target
   suffix and any desired next write position. A list of length m
   needs at most 5m+4 appended residues.
2. **Shorten the old output.** For a nonempty list of n offsets
   try its five rotations. Each digit contributes the lengths
   1, 1, 1, 0 and 2 in some order. The [average](../../../Rule30/ForwardLoomBobbinSuffix.lean)
   length of the next list is exactly n. Choose a shortening if
   one exists. Otherwise all five lengths equal n.
3. **Break ties by growing one lineage.** Rotate the first offset
   to 4. Its children are 2,3. Now repeatedly add 4 to all offsets.
   The leading 2 remains a 2 and the next 3 goes through 1, 0,
   then 2,3. So every three rotations gain one leading 2.
   If no shorter choice existed within 3n+1 rotations, the leading
   block alone would exceed the allegedly constant length n.
   This [forces a shortening](../../../Rule30/ForwardLoomBobbinSuffixShrink.lean).
4. **Work backwards.** Repeat until the original offset list
   vanishes. Reverse this schedule using step 1, beginning with the
   desired target FIFO. Place the resulting suffix in the original
   input. No target simulation or halting oracle enters the construction.

For a prefix of n X/Y records the common sweep number is at most
B(2n)+3, where B(k) = k(3k+5)/2. A raw prefix containing n ones has
bound B(4n)+2. The suffix length is at most linear in the target
length for a fixed prefix, with a coefficient that can be exponential
in the sweep bound. The command date of the common sweep can vary
with the target.

## Examples

Here `1` selects Y and `0` selects X. Each combined record string
gets one final zero. The third column gives an ordinary binary tape.

| Record prefix | Added records | Target | Sweeps to matching FIFO |
| --- | --- | --- | ---: |
| `11` | `1110111` | empty | 4 |
| `11` | `1111011110000101111` | `001000` | 4 |
| `00000` | `0000` | empty | 3 |
| `00000` | `01000010000` | `001000` | 3 |

```sh
python3 -m research forward_loom_bobbin_suffix 11 001000
python3 -m research forward_loom_bobbin_suffix 00000 ''
python3 -m research forward_loom_bobbin_suffix 001 010000 --write 4
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_suffix.py
lake build Rule30.ForwardLoomBobbinSuffixRaw
```

The script first builds the suffix, then independently checks the
result by running the compiled FIFO through the prescribed sweeps.
The tests also compare full command tapes after the join.
