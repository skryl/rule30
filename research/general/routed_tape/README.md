# A pass through independently loaded pairs

Every round of this Rule 30 run writes into a fresh pair of cells.
**A result from the preceding round selects one of the two cells.
The other keeps its independently chosen bit.** Both cells then
become the inputs to the next gate. Any finite sequence of pairs
works on a common period-2,961 left background and blank right
background.

```sh
python3 -m research routed_tape 11 01 11 00 10 11
python3 -m research routed_tape 11 01 11 00 10 11 --flips 0001
```

The first argument sets U and V. The remaining arguments are the
five destination pairs. In the diagnostic, just one cell differs
at tick 28. The next two destinations both start at 1. At tick 56
the changed calculation clears the opposite cell.

| Observation | Physical sites | Ordinary | Diagnostic |
| --- | --- | --- | --- |
| Tick 5, first preload | −37 and −33 | 01 | 01 |
| Tick 28, first write | −14 and −10 | 11 | 01 |
| Tick 31, next read | −11 | 0 | 1 |
| Tick 33, second preload | −51 and −47 | 11 | 11 |
| Tick 56, second write | −28 and −24 | 01 | 10 |

## What changes at a destination

A round begins with the register `U111V1`. At tick 1, site 5
computes NOT V. At tick 2 this value reaches site 4. The receiver
at site 3 holds U XOR V at tick 3. By tick 5, the next six-cell
packet reads `A111B1`. Its rays are y = −42 through −37, where
y = physical site − tick.

Tick 28 leaves the *same rays* at `C111D1`. The four outcomes
below include all possible values of A and B.

| U,V | C,D | Effect |
| --- | --- | --- |
| 00 | A, B | Preserve both |
| 01 | A, NOT B | Flip B |
| 10 | A, B | Preserve both |
| 11 | A XOR B, B | Flip A if B is 1 |

Thus U chooses the eligible target, V enables the operation,
and the previous value B controls the low write when U = 1.
The next round starts with U = C, V = D, 14 sites to the left
and 28 ticks later. It reads C XOR D at tick 31.

For the first input `(1,V)` and successive preloads `(A,1)` and
`(B,1)`, let R = A XOR V. The first write is `(R,1)`, so the
next read reports NOT R. The second write is `(B XOR R,R)`.
If R = 0 only the right cell changes. If R = 1 only the left
cell changes. Either address can therefore be selected by an
actual computed bit.

The replay accepts three diagnostic flips at offsets 1, 2 and 3
and an optional fourth on the low output at offset 28. Each of
these four changes reverses R in the two-round example. The
complete unread program is restored after both choices. Another
test allows *any* number of intervening pairs with high cells 1
and arbitrary low data. Flipping one of the first three intermediate
cells affects every later output pair and at least one subsequent
physical read through the end of that sequence.

## How the row is prepared

The two source bits occupy sites 0 and 4. The destination pairs
are compiled into the negative cells. They appear as independent
raw bits at each scheduled preload. Input U and V never enter the
compiler for those negative cells.

Each 42-cell command is packed lowest site first. Its base word
is `0x20f1296117c` for B = 1 or `0x20f12971953` for B = 0. Invert
the low bit of that word when A = 0. The rest of the row is determined
by the following requirement. On advancing 28 ticks and shifting
42 rays left, all negative cells must equal the next program.
The exact XOR dependence on the left edge of a light cone lets
the compiler solve this one bit at a time, working from the last
instruction back to the first.

After the initialized pairs are exhausted a 14-tick instruction
keeps passing the pair to fresh cells. It writes `(1, U AND NOT V)`
and then alternates its second bit. Its infinite left program has
a 142-cell prefix and a repeating block of 2,961 cells. A verified
sequence of `010` markers in that block bounds the effect of
inverting each earlier instruction. For n destination pairs,
only sites −206−2961n through 5 can need a patch. The same left
phase and period apply to every tape and its two source bits.
The replay uses only the smaller window needed to show one pass.

## What can be read again

For a fixed incoming pair, applying the same operation twice to
a destination restores its old value. Starting from the source
pair and the ordered list of outputs, a decoder can therefore
recover the full original list of pairs. The history consists of
samples at successive times.

With n initialized destinations, move the same observations
forward by any multiple of 2^(6 + 42n) ticks and equally many
physical sites to the right. The same preloads and outputs reappear
on their original rays. This is a consequence of the dyadic return
of every finite right prefix. The later pass recovers the original
preloads. Feeding the written sequence back as the next pass's
preloads, and extending a tape of arbitrary data during a run,
remain open.

The [repeating switch](../target_switch/README.md) uses another fixed
background and makes the same conditional choice indefinitely
with destinations always preloaded to 11.

| Lean file | Result |
| --- | --- |
| [TargetsData](../../../Rule30/Crossing/TargetsData.lean) | Four command variants and full program protection |
| [BankGround](../../../Rule30/Crossing/BankGround.lean) | Explicit periodic background and synchronized inversion |
| [BankTape](../../../Rule30/Crossing/BankTape.lean) | Compiler, finite patch bound and continuing operation |
| [BankPass](../../../Rule30/Crossing/BankPass.lean) | Every physical address and read in an arbitrary pass |
| [BankHistory](../../../Rule30/Crossing/BankHistory.lean) | Reversible history and simultaneous period for the samples |
| [BankCarry](../../../Rule30/Crossing/BankCarry.lean) | Target choice and arbitrarily long causal links |

```sh
lake build Rule30.Crossing.BankCarry
python3 -m unittest discover -s tests -p test_routed_tape.py -v
```
