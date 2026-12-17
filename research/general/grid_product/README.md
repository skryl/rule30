# How much of an old tape reaches a later decision?

[GridWire](../grid_wire/README.md) reads the output of a three-bit Peres gate at a fixed site. Let the same Rule 30 evolution continue. Every three ticks the same site performs another operation on the preceding result. The operation can keep it, invert it, clear it or set it. Three more literal input positions become available on every turn.

**Even deciding whether the old result matters requires growing memory.** Split the trailing tape after $6D+8$ digits. Give a predictor the rest of the tape, the clock, the initial three bits and the position of the split. If the predictor knows the prefix only through a stored summary, that summary must have at least $D+1$ possible values. This holds even if we ask only for every second decision in a suitable block of $D+1$ late turns. There are infinitely many such blocks, with dates fixed independently of the input.

For example, take $D=2$, no extra spacing and initial bits `110`. The split follows 20 trailing digits. A single bit of stored information cannot suffice to predict whether operations 9, 11 and 13 depend on their respective predecessors for all possible continuations. [The proof](MEMORY.md) gives a separate lower bound for predicting the raw bit at **site 1**.

## One physical orbit

Use the spatially periodic background with a one at each multiple of seven. The tape bit at index $i$ toggles initial site $-i$ when high. Put the following bits on that tape, starting at index zero.

1. Start with $112m+5$ zeros for any $m\ge 0$, then a one.
2. Append the three input bits $b,c,d$.
3. Append arbitrary digits $w_0,w_1,\ldots$. Pad a finite word with zeros.

Site 1 first gives consecutive highs at ticks $112m+5$ and $112m+6$. At tick $B=112m+9$ its value is $d\oplus(b\land c)$. This is operation zero's incoming bit. A listener that watches from the beginning can use the first pair to start a three-tick clock.

At tick $B+3j$, write $x_i$ for the current value at site $i$. The Rule 30 updates over the next three ticks have the form

$$
x_1^{\rm next}=\mathrm{data}\oplus(\mathrm{keep}\land x_1).
$$

Both coefficients are functions of the six neighboring cells $-2,-1,0,2,3,4$. When `keep` is high, flipping just the old result in a diagnostic run reverses the next result. When `keep` is low, it leaves the next result unchanged. The coefficients describe what the unaltered orbit does. They can be measured locally at every turn.

| keep | data | Result |
| --- | --- | --- |
| 0 | 0 | Clear |
| 0 | 1 | Set |
| 1 | 0 | Keep |
| 1 | 1 | Invert |

A local address selects which of the next two input digits can switch `keep`. The unedited comparison changes that one digit on the initial tape. The already generated result and the address remain fixed. The previous tick's result itself influences the address. [The gate calculation](GATES.md) separates this local test from comparisons of whole input tapes.

## What the bound means

The theorem lower-bounds the number of distinct prefix summaries needed to reproduce later physical decisions from the remaining **literal input**. The state count $D+1$ corresponds to at least $\lceil\log_2(D+1)\rceil$ bits. A later incoming physical cell may already carry some of that history. Giving a decoder those evolved cells for free would be a different experiment.

Every finite test uses a finite disturbance of one fixed periodic background. No external queue, history of predicted states, or sequence of commands is supplied. The three-tick register has one bit. The growing information is distributed in the evolution. The proof gives no way to address an arbitrary stored word on demand, compile a universal machine, or identify halting from an unbounded computation. The late windows serve as tests of information flow. A high in them has no special halting meaning.

## Reproduce the checks

From the repository root run

```sh
python -m research.general.grid_product.grid_product
python -m unittest discover -s tests/python/general -p test_grid_product.py -v
lake build Rule30.GridProductPipeline
```

The [replay](grid_product.py) uses the [packed Rule 30 cone](../grid_wire/grid_wire.py) for individual runs and an independent parallel update for truth tables. The [tests](../../../tests/python/general/test_grid_product.py) check all 128 local windows, every three-turn program including its side bits, the gate's use of fresh input, and both raw and diagnostic mixed differences. The largest matrix entry covers $2{,}097{,}152$ initial assignments. The [Lean root](../../../Rule30/GridProductPipeline.lean) imports all of the proofs in this study.
