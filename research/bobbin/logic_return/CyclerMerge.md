# Adding live populations in the five-rule source

A unary population is a contiguous run of high labels. Each label in the initial queue occupies one five-bit slot, with a single one at that index. These are source sweeps of the cyclic five-rule queue. No claim about a physical Rule 30 alarm follows.

## Exact arithmetic

Two histories preserve their entering phase at every sweep. A label may be repeated any number of times or interleaved with labels from the other input. For each column, the entire resulting word is shown.

| History | Input 1 | Input 4 | Input 0 | Input 2 |
|---|---|---|---|---|
| `collapse` | `1` | `11` | | |
| `sumPath` | | | `0` | `0` |
| `14430` | | | `0` | `02` |
| `14014430` | | | `02` | `0` |

The two long histories have 65 sweeps each. Their literals and kernel checks are in [Merge](../../../Rule30/BobbinLogicReturnCyclerMerge.lean) and [MergeWeights](../../../Rule30/BobbinLogicReturnCyclerMergeWeights.lean).

Starting with `2^x 0^y`, the history `04` first writes `1^x 4^y`. Each group of three sweeps at phase four replaces each 4 with 14 and keeps every 1. After `j` groups, `collapse` turns every 4 into 11, so every original 0 has written exactly `j+2` ones. A final sweep at phase three converts the resulting register into zeros. In total `68+3j` sweeps leave precisely

```
0^(x+(j+2)y)
```

No separating markers or decoder are needed. The delay `j` is programmed in advance. The two live populations `x` and `y` are independent. This is multiplication by a programmed constant.

For any positive pair of weights `a,b`, reverse Euclidean subtraction constructs a history mapping each 0 to `0^a` and each 2 to `0^b`. If `a < b`, prepend `14430` to the program for `a,b−a`. If `a > b`, prepend `14014430` to the program for `b,a−b`. Equal weights use `sumPath` followed by scaling. `Merge.planned` bounds the common history by `135+8(a+b)` sweeps. `Merge.binary` proves the exact answer `0^(b x+a y)` on the original binary source, with an arbitrary left and right continuation and final phase.

## The next instruction

[MergeRun](../../../Rule30/BobbinLogicReturnCyclerMergeRun.lean) compiles a transparent phase history into an initial binary queue. For a history of length `h` its two steering words need at most `120 ceil(h/2)^3 + 30 (|L|+|R|)` high slots, independent of the population lengths. The fresh words `L,R` appear on either side of the resulting register. The inputs still take exactly `x+y` high slots.

`Merge.choose` chooses the two arms of the [existing dispatcher](CyclerRelay.md) on that same run. Here the promised predicate is `(x+(j+2)y+k) mod 5` in `{0,2}` after `k` additional increment passes. `Merge.halts` identifies eventual exhaustion with exhaustion of the selected state. `Merge.bank` directs the selected arm into independently loaded [accumulators](CyclerHead.md) and proves their values for every later triple of sweeps. The table, durations and branch programs are still finite controls. No recurrent supply of arbitrary instructions is established.

## Replays

The Python runner stores long words by shared concatenation and applies only the five literal appendants. In command order the arguments are `a b x y`.

```sh
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_merge 7 11 2 3
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_merge 7 1 0 2 --passes 1
python -m research.bobbin.logic_return.bobbin_logic_return_cycler_merge 7 1 2 2 --passes 1
python -m unittest tests/python/bobbin/test_bobbin_logic_return_cycler_merge.py
```

| Coefficients | Inputs | Sweeps | Binary commands | Result |
|---|---|---:|---:|---|
| 7, 11 | 2, 3 | 101 | 250,660,527 | 43 literal zeros |
| 7, 1 | 0, 2 | 130 | 95,885,703,620 | residue 0, no highs |
| 7, 1 | 2, 2 | 130 | 95,885,672,025 | residue 2, one high at phase 0 |

The last two seeds differ by exactly two slots. After the selection the first queue drains, and the other keeps a high indefinitely.
