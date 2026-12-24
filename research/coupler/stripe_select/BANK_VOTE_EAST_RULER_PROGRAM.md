# A stored timing program and a changing word on one chain

An arbitrary n-bit program can precede a changing w-bit word on
the **same physical chain of transfers**. The program is a sequence
of immediate versus delayed handoffs. Every common launch executes
the same program. The later w decisions take every possible word,
once in each 2ʷ consecutive launches. Their first difference from a
fixed reference selects the following western marker.

Both widths are arbitrary. The compiler needs one initial cell per
program bit. The program alone determines the finite input, for all
w. One spacing works for every program at the specified widths.

## The row and the transfers

Use the [eastern layout](BANK_VOTE_EAST.md). In the frame moving one
cell east per tick, place these consecutive initial cells.

| Sites | Contents |
|---|---|
| 0 through 31 | The usual 32-bit scan fixture |
| 32 through 31 + n | The literal program cells, read east to west |
| 32 + n | Low |
| 33 + n | High |
| Elsewhere | Low |

The rightmost high stays high. Its western neighbor alternates, so
at every even tick the transfer at site 31 + n is immediate. Rule
30 complements this source and transfers its XOR into the next
cell. From there follow the [one-cell guard](BANK_VOTE_FLOW.md).
The chain continues indefinitely.

At tick mH, where H is a common clock, all program cells have
returned. The n choices after the first transfer reproduce the
requested program. The answers and handoff dates on this prefix
also return, measured from launch. The
[literal correspondence](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramLiteral.lean)
preserves exactly the first difference between programs.

## The changing operand

Let Mᵢ be the scan marker depth at tick 2ⁱH on this input. Every
chain crosses those lines after processing the entire program and
the intervening scan region. At each of the first w markers take
the answer and the immediate flag for the transfer following its
handoff. Both words have the [counter law](BANK_VOTE_EAST_RULER.md).
Each is a reversible code of m. They encode the same state.

All w answers and timing choices finish before tick (m + 1)H.
The first mismatch in either code, against its corresponding
reference, identifies the marker Mₖ at that tick. Full agreement
means k ≥ w and includes unbounded reads. The raw marker
candidates through the mismatch are fixed-sign copies of those
signals. The scan's one-tick write feeds the next chain.

For a common sufficient spacing take Q = 2ⁿ⁺⁴⁷ and j = n + 33.
The [estimate](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramWindow.lean)
uses H = Q times the odd factor 1 + 2(j + 48 + 2Q × 2ʷ)².
The [compiler](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramLoad.lean)
and [main proof](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramResult.lean)
cover every program and width. The shorter spacings below were
checked directly.

A program controls real waiting decisions. It can change the
marker positions and the encoding signs. The marker **rank**
still follows the exponent of 2 in m + 1. The observer identifies
H and the sparse positions. No instruction set interpreting these
timing words as general-purpose code has been established.

## Independent replay

The [native check](coupler_stripe_select_bank_vote_east_ruler_program.py)
exhausts the literal loads directly. At H = 4194304 it ran each
two-bit load through tick 67108864. For each program, all eight
three-bit answer words and all eight timing words occurred twice.
The latest sampled handoff in any row was 115 ticks after launch.

| Program | Initial cells east to west | First three marker depths | Answer reference | Timing reference |
|---|---|---|---|---|
| 00 | 00 | 16, 18, 21 | 000 | 010 |
| 01 | 01 | 17, 24, 25 | 010 | 011 |
| 10 | 11 | 15, 16, 18 | 010 | 100 |
| 11 | 10 | 23, 25, 27 | 111 | 111 |

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastRulerProgramResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_ruler_program
```
