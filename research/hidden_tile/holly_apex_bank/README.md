# Four live X/Y records at one Apex station

Two autonomous programs use exactly the same register and read sites.
Each has one fixed control for all 16 inputs. In both programs the
western and eastern exteriors can be chosen periodic, independently of
those inputs. The program changes only when we choose a different
initial control.

Write `abcd` front first. Each letter is a whole Bobbin record. A zero
stands for X = `01000`, a one for Y = `00100`. The label used in the
code is `a + 2*b + 4*c + 8*d`. Input `0011` therefore has label 12.

| Program | Ticks per return | Stored fields after one return |
| --- | ---: | --- |
| Five Bobbin pops | 35,384 | `b c d (NOT a)` |
| Nonlinear feedback | 40,708 | `b c d (a XOR NAND(c,d))` |

## Where the bits appear

At tick 663 after each return, including the initial start, sample the
same five sites on one Rule 30 orbit.

| Site | −518 | −458 | −361 | −365 | −532 |
| --- | --- | --- | --- | --- | --- |
| Physical bit | a | b | c | d | NOT a |

All sixteen settings of the first four cells occur. No lookup table is
needed to recover those four Boolean values. Between samples a single
packet encodes the records jointly, with 16 possible phases. The
stationary return is to site zero. The packet travels during the turn.

## Five Bobbin pops

Bobbin's cyclic list of appendants is `10000, 00100, 01000, 0, 00110`.
At the beginning of a five-pop block, X appends Y and Y appends X. The
other three records survive. By induction this one Rule 30 control
matches Bobbin at every multiple of five pops. The bit at −532 appears
as the next tail at −365 and three further returns later as the head
at −518. After eight returns the original four bits recur. This
20-symbol family of source queues never empties.

Lean proves the correspondence in
[Bank](../../../Rule30/HiddenTileHollyApexBank.lean) and
[BankRun](../../../Rule30/HiddenTileHollyApexBankRun.lean).
See `sourceRun`, `installed`, `faithful`, `release` and `reread`.

## Two NAND operations on the same orbit

A different repeating instruction retains all four bits of information.
Its map is a permutation consisting of a 15-cycle and the fixed state
`1111`. With the first two slots clear, each of the first two answers
is a NAND. Set `r = NAND(p,q)` and `s = NAND(q,r)`.

| Return | Four measured cells in order | Meaning |
| ---: | --- | --- |
| 0 | `0 0 p q` | Two inputs and two cleared slots |
| 1 | `0 p q r` | First NAND, both inputs retained |
| 2 | `p q r s` | Second NAND consumes the first answer |

The actual last cell at tick 82,079 is NAND of the actual cells
−361 and −365 at tick 41,371. Both operands and both answers are still
present at tick 82,079. Nothing is changed after initialization. The
first answer also equals the eventual emptiness predicate for Bobbin's
separate two-record queue followed by one extra zero. This is equality
of Boolean functions. The feedback instruction does not simulate the
intermediate pops of that separate queue.

See [BankGate](../../../Rule30/HiddenTileHollyApexBankGate.lean) and
[BankCascade](../../../Rule30/HiddenTileHollyApexBankCascade.lean), especially
`Gate.feedback`, `Gate.orbit`, `Gate.cascade` and `Gate.sourceNand`.

## Separate one-cell intervention

For the five-pop control only, force site +175 low at tick 34,977.
This changes one of the sixteen logical transitions. Input `0011`
now returns `0110` in place of `0111`. The other fifteen transitions
retain their ordinary answers. Thus `00pq` appends NAND in this
diagnostic as well. The ordinary rotation then rereads the changed
answer. This experiment imposes an edit. Neither autonomous program
uses that edit. [BankWrite](../../../Rule30/HiddenTileHollyApexBankWrite.lean)
proves the result for arbitrary admissible continuations.

## Verification and bounds

The proofs compose the Apex launch, Cross, moving Four operations and
Lift, with a western continuation available on every return. The replay
uses a finite prefix of the control and exact Rule 30 light cones. The
five tests include all sixteen inputs for both programs and the separate
intervention, four returns and five sets of raw samples per input.

```sh
make orbit_fast preload_fast
APEX_BANK_FULL=1 python -m unittest discover -s tests -p 'test_hidden_tile_holly_apex_bank.py'
python -m research hidden_tile_holly_apex_bank
```

These four slots show repeated physical data reuse. They provide no
unbounded storage, coupling to a growing source queue or intrinsic halt
signal for a universal machine.
