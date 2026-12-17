# Every four-cell action on one orbit

[Choose actions and inspect the read times](https://rule30.computer/#circuits?demo=storage&mode=actions&state=5&t=271666)

Rule 30 has a finite seed that visits **all 8,192 possible actions** of a pair of arbitrary boundary signals on four consecutive right-moving cells. These include reversible controlled gates. The same exterior works for every input and every requested action.

Place the data bits D, C, B, A at positions 0, 1, 2, 3. At position 4+j write bit j of 40198734, low bit first, for 0 ≤ j < 26. Fill the rest of the line with zeros. At tick t read A, B, C, D at t+3, t+2, t+1, t. A single tick in this moving frame updates A by XOR with the OR of the right two exterior bits, B by XOR with the OR of A and the nearest exterior bit, C by XOR with A OR B, and D by XOR with B OR C.

The [table algebra](../../../Rule30/ActionTable.lean) characterizes the achievable maps. Each map has the form

```
A' = A xor a
B' = B xor b(A)
C' = C xor c(A,B)
D' = D xor d(A,B,C)
```

Here a is a bit, b a two-entry table, c a four-entry table, and d an eight-entry table. The parity of c equals the parity of d for each fixed A. These two constraints leave thirteen independent bits. The proof shows that every tick obeys them and that composition preserves them. Theorems `unique` and `encode_decode` establish an exact thirteen-bit representation.

[ActionCoverage.lean](../../../Rule30/ActionCoverage.lean) checks eight 8,192-tick segments in parallel, each on all sixteen inputs. [ActionTiming.lean](../../../Rule30/ActionTiming.lean) identifies these segments with the physical orbit. Every segment starts with the original exterior. The starting register actions let us normalize A, B and D on input zero. A kernel-checked bitset proves that a suitable segment covers each of the resulting 1,024 signatures. Undoing the initial register action by a time shift proves full coverage.

In namespace `Rule30.Actions` the main theorems are

| Theorem | Meaning |
| --- | --- |
| `finite`, `positions` | The seed occupies at most 30 sites. Four raw Rule 30 sites are read at each tick. |
| `periodic` | Adding 65,536 ticks preserves the register map. |
| `realizes`, `phase_ok` | Each legal action occurs before tick 65,536. The executable function `phase` finds the first occurrence. |
| `arbitrary_controls` | Every result of any finite list of freely supplied signal pairs occurs on this autonomous orbit. |
| `every_identifier`, `equal_iff` | All 8,192 signatures occur and they distinguish precisely the distinct register maps. |
| `next`, `growing` | Any sequence of legal actions can be sampled in order, with gaps from 1 to 131,071 ticks. |

For the last row, choose one time per lap whose register map equals the desired cumulative composition. These times depend only on the instructions. The register passes through all the other actions between samples. The schedule is chosen by the observer. The seed does not encode the desired instructions.

Run `python3 -m research actions` to replay the full period using scalar integer updates and verify all 1,048,576 input-time pairs. The example reads at ticks 0, 70,148, 135,518, 211,960 and 271,666. The four changes between readings are D xor-equals A AND C, A xor-equals 1, D xor-equals A AND C, A xor-equals 1. The net change is D xor-equals C.

## Wider strips with a freely supplied boundary

[Controlled.lean](../../../Rule30/Controlled.lean) gives a separate constructive result for arbitrary finite widths. Number the strip from right to left starting at zero, as in [Arithmetic.lean](../../../Rule30/Arithmetic.lean). Let p be any formula in n input bits built from true, variables, negation and conjunction. Let d be its maximum nesting of conjunctions. Choose a target j ≥ n + 4d and a width m > j.

The executable `Rule30.Controlled.Formula.controls` produces a list of boundary signal pairs from p, j and m. Theorem `Rule30.Controlled.Formula.computes` proves that for every initial strip the target is toggled by p on the first n bits and every other bit is restored. Scratch bits can begin in any state.

First, on width m we can undo a zero-boundary tick with another 2^m − 1 such ticks. Transporting a toggle through one tick and cancelling the lower changes gives a new control farther into the strip. Applying a pair of toggles twice restores the earlier target and extracts a Boolean difference on the later target. These operations yield NOT, CNOT and a controlled product at arbitrary depths. Two more differences compute the conjunction of two subformulas without retaining the scratch values.

These words can be very long. At width seven the compiler emits 29,527,040 pairs for input zero AND NOT input one with target six. Its correctness is proved symbolically. Realizing all such actions on autonomous orbits of unbounded widths remains open. Also, a fixed finite strip has bounded memory, even if every action on it is available. Neither result supplies the unbounded autonomous feedback needed for Turing universality.
