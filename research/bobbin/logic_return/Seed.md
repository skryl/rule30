# One word determines the whole two-stack controller

The [framed two-stack compiler](Tail.md) needs three blocks at every
program phase. Each block has four words, so a program with n
appendants appears to require 12n independent words. For any table
with a nonempty appendant, **one finite word determines them all**.

[Lean proves the reduction](../../../Rule30/BobbinLogicReturnCallsAgesSeed.lean).
It is an exact search reduction for this particular controller
design. The existence of an accepted seed is open. A positive check
would prove unbounded cyclic tag simulation with exhaustion
equivalence in the five-rule Bobbin source for that table. The
physical Rule 30 construction and alarm have separate obligations.

## What to search

Choose any phase j with a nonempty appendant. In its active block
with an empty pending stack, take the last control word of the
header test. Pass that word through a single sweep with entering
phase 1. The resulting list of high residues is the **seed**.

No seed of length at most **23** passes even the two necessary
header phase tests. This is a finite computational bound. The length
is measured after the first sweep, so the corresponding original
word may have arbitrarily many letters 3.

```sh
g++ -O3 -march=native -std=c++17 research/bobbin/logic_return/tail_search.cpp -o /tmp/tail-search
python -m research.bobbin.logic_return.bobbin_logic_return_seed --constraints | /tmp/tail-search 23
python -m research.bobbin.logic_return.bobbin_logic_return_seed --table 01 '' 0 --phase 0 --seed 01234
python -m unittest tests.python.bobbin.test_bobbin_logic_return_seed
lake build Rule30.BobbinLogicReturnCallsAgesSeedFilter
```

[The native search](tail_search.cpp) meets in the middle on eight
phases of each branch. Through mass 23 it compares 110,522 partial
matches on the remaining phases. None survive. This applies to every
table here because the header paths are independent of its
appendants. [Lean links the seed to these paths](../../../Rule30/BobbinLogicReturnCallsAgesSeedFilter.lean).
The native enumeration itself runs outside Lean. The example seed in
the third command is deliberately rejected.

## Why the rest is forced

```text
 first-sweep seed at j
          │
          ├── zero data ──→ empty pending    ┐
          └── one data ───→ nonempty pending ┴── zero data around the cycle
                                              │
                               every active last word
                                              │
                        end marker with nonempty pending
                                              ↓
                                  folded echo program
                                              │
                         one-bit trial determines split
                                              ↓
                              echo middle and last words
                                              │
                           end marker on the return trip
                                              ↓
                             folded empty-pending program
                                              │
                                remove known final word
                                              ↓
                               every active middle word
```

1. The [last-word reconstruction](../../../Rule30/BobbinLogicReturnCallsAgesSeedLast.lean)
   finishes the header from the seed. In the data call, zero leaves
   the pending stack empty and one appends a nonempty string. Both
   possibilities occur at the next phase. Repeated zero data then
   visit every phase while preserving each pending flag.
2. At an end marker with pending data, the last word must print the
   next echo program as `M ++ 222 ++ L`, where M and L are its
   middle and last words. Even a long run of twos inside M or L
   does not introduce any ambiguity.
3. For the [echo split](../../../Rule30/BobbinLogicReturnCallsAgesSplit.lean),
   put the encoded one-bit word `1` in front of this folded program.
   After 162 source sweeps a valid echo has the same M and L with
   **81** separating twos. Removing the known front leaves
   `M ++ 2⁸¹ ++ L`. The longest common suffix with the original
   folded word is exactly `222 ++ L`, since M cannot end in a two.
   This trial is a deduction about possible controllers. No trial
   or reinitialization is part of the simulated program.
4. The [middle-word reconstruction](../../../Rule30/BobbinLogicReturnCallsAgesSeedMiddle.lean)
   now runs the echo end marker to obtain the folded active program
   for an empty pending stack. Its final word is already known.
   Removing the known suffix recovers M. The nonempty appendant at j
   and repeated zero data determine the other middle words. True
   headers determine the data programs everywhere.
5. [The checker](bobbin_logic_return_seed.py) verifies **every**
   required transition of the resulting table. Reconstructing some
   of its entries from forced paths alone would miss conditions on
   the other branches. The Lean theorem `Seed.rebuilt` shows that
   the procedure reconstructs any valid table exactly, and
   `Seed.search` proves both directions of the existence criterion.

## Why a middle word cannot end in 2

Given the exiting phases and a known suffix of the input, one can
determine the corresponding suffix of the output without knowing
any preceding letters. This follows from
[bijectivity of the suffix action](../../../Rule30/BobbinLogicReturnCallsAgesEdge.lean)
on phase histories.

A suffix of k twos survives the true header. A push of m digits
would expand it to `5ᵐ k` twos. The actual payload uses only
digits 1 and 3 in base five, so a nonempty push contributes fewer
than `5ᵐ−1` twos. If k is positive, the next control word therefore
ends in strictly more twos. A zero-length push cannot reduce this
count. Repeating a nonempty push on the finite table eventually
exceeds the lengths of all available control words.

A trailing 4 also fails. It remains a 4 after each pair of push
shifts, contradicting the required payload of twos. See the
[local push calculation](../../../Rule30/BobbinLogicReturnCallsAgesPush.lean)
and [cycle proof](../../../Rule30/BobbinLogicReturnCallsAgesCycle.lean).
For both echo and active blocks,
[Lean also checks the intermediate restriction](../../../Rule30/BobbinLogicReturnCallsAgesCuts.lean).
At every cut from 0 through 87 sweeps along the true branch the
middle word must remain nonempty and end in 0, 1 or 3.
