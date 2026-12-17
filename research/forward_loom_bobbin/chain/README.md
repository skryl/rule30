# A generated NAND record controls XOR exhaustion

The ordinary Bobbin table suffices for a compact three-write run
with a decision by eventual exhaustion. Both independent inputs
come from exchanging X and Y. The first two reported commands write
the two values. The third writes their NAND. The tape later empties
exactly on unequal inputs. **Clearing just the high in that NAND
daughter when it is appended prevents both exhaustions.**

Use X = 01000 and Y = 00100. Start with 77 records and one extra
zero, for a tape of 386 symbols. The two data choices exchange
record positions 11 and 12 for y and 14 and 15 for x. The
construction is given literally in
[Chain](../../../Rule30/ForwardLoomBobbinChain.lean). After two ordinary
sweeps, at command 771, the one-position FIFO has write position
zero and residue word

    033 y (2+x) 202341100312110143.

Here y and 2+x each occupy one digit. All four inputs have the
same fixed suffix. A short search found it using the phase action
from the [finite circuit compiler](../circuit/README.md).
The Lean checks are independent of the search.

## The unedited run

Each report is a high source command appending P = 10000 for false
or Y = 00100 for true. The following are zero-based command numbers.

| x,y | Writes x | Writes y | Writes NAND | First empty |
| --- | ---: | ---: | ---: | ---: |
| 0,0 | 1035 | 1175 | 1286 | never |
| 0,1 | 1035 | 1176 | 1256 | 1918 |
| 1,0 | 1031 | 1195 | 1366 | 1974 |
| 1,1 | 1031 | 1196 | 1360 | never |

[ChainLaunch](../../../Rule30/ForwardLoomBobbinChainLaunch.lean) proves
the ordinary high commands and their appendants. The rows arise
after 4, 6 and 8 generations of the same unedited run.
[ChainEnd](../../../Rule30/ForwardLoomBobbinChainEnd.lean) proves the exact
empty-tape equivalence at every command, including perpetual
survival on the equal inputs. No knowledge of any command number
is needed for exhaustion.

## A single changed bit

Immediately after the third write, clear the unique high of its
newly appended word. The positions below are zero-based indices
from the front of the resulting queue. Each edit preserves the
length and the phase. Every subsequent transition uses the
ordinary rules.

| x,y | Edit time | Queue index |
| --- | ---: | ---: |
| 0,0 | 1287 | 52 |
| 0,1 | 1257 | 51 |
| 1,0 | 1367 | 70 |
| 1,1 | 1361 | 69 |

[ChainVeto](../../../Rule30/ForwardLoomBobbinChainVeto.lean) proves the
single-site change, the subsequent command law and permanent
survival of all four edited queues. These are diagnostic trials.
The construction concerns the fixed source on four inputs. A
general conversion from compiled gates to exhaustion, or a physical
Rule 30 installer for this family, remains separate work.

    python -m research forward_loom_bobbin_chain
    python -m research forward_loom_bobbin_chain --erase
    python -m unittest discover -s tests -p test_forward_loom_bobbin_chain.py
