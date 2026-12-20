# A test that returns on zero

A single fixed installation implements a cyclic instruction on the
original five-rule source. Pick either register and any three words of
the [ordinary two-counter controller](CM2.md) as the successor.

* **Zero** returns to the same test with both registers unchanged.
  The complete binary word and cursor return every two sweeps.
* **Positive** decrements the chosen register, preserves the other and
  transfers both values into the given successor at sweep 47.

There is one copy of each counter. Changing the values leaves all
three controller words untouched. The zero branch reproduces its
control indefinitely, including the entire program it would use on a
positive input. Its data also repeat, so it never changes branches on
its own. The positive branch consumes this copy of the control.
Regenerating the program across a changing sequence of live tests
remains open.

## Replay the two-label programs

Label 0 tests the chosen counter. Zero goes to label 0. A successful
decrement goes to label 1, which clears the queue. The two choices
of operand are [checked in Lean](../../../Rule30/BobbinLogicReturnLatchResult.lean)
for all natural counter values. The [replay](bobbin_logic_return_latch.py)
evaluates the five binary appendants using shared concatenations.
A sweep consumes all bits present at its start.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_latch --side x --x 0 --y 3
python -m research.bobbin.logic_return.bobbin_logic_return_latch --side x --x 2 --y 3
python -m unittest tests.python.bobbin.test_bobbin_logic_return_latch
lake build Rule30.BobbinLogicReturnLatchResult
```

| Test | X | Y | Initial bits | Sweeps | Commands elapsed | Checkpoint |
|---|---:|---:|---:|---:|---:|---|
| X | 0 | 3 | 377,238,955 | 2 | 754,477,910 | Identical binary word |
| X | 2 | 3 | 377,239,285 | 97 | 1,632,505,905 | No highs remain |
| Y | 3 | 0 | 292,396,955 | 2 | 584,793,910 | Identical binary word |
| Y | 3 | 2 | 292,397,285 | 97 | 1,408,045,770 | No highs remain |

Any remaining low bits drain without producing more bits. The proof
also allows an arbitrary finite two-counter program to process the
released counters. Its continuation still has a preset step budget.

## How one digit releases the program

Encode a counter n using H(n) = (5^n − 1)/4 repetitions. The tested
register uses the high residues `22000021223`. A spare placed before
the tested register uses `1`, and a spare after it uses `2`.

With the tested register empty, all remaining residues are 0, 1 or
2. Starting at cursor zero, the source exchanges 1 and 2 and leaves
0 alone. The next sweep restores every slot.

With a positive value n+1 there are 5H(n)+1 copies of the tested
block. On the following entering history the groups of five leave
their full history unchanged. Each yields one zero residue, exactly
the ordinary register unit.

```text
first seven phases   remaining forty phases
0111113              4124444444111212444312343304444444444330
```

The extra block changes the first phase from 0 to 1, then disappears.
This makes each program bank after the register start decoding one
sweep earlier than those before it. All reach their intended
destinations together. The spare reaches phase 4 on its seventh
sweep, converting each repeated residue to an ordinary zero. Both
registers are in the standard format at sweep 47. The phase equations also
close around the whole FIFO, so no outside clock or reader issues
the decrement.

[Block and decoding proofs](../../../Rule30/BobbinLogicReturnLatch.lean) ·
[Full queue](../../../Rule30/BobbinLogicReturnLatchFrame.lean) ·
[Zero return and positive continuation](../../../Rule30/BobbinLogicReturnLatchCycle.lean)

The result concerns the five-appendant source. A physical Rule 30
alarm for a universal computation remains a separate goal.
