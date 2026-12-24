# A returned bit steers an infinite chain of CNOTs

After **each** [self-timed depth write](BANK_VOTE_DEPTH.md) on the
high seed, the result is the source of a CNOT on the next deeper
cell. The target becomes the next source. This continues forever.
A second output controls whether the following transfer happens
immediately or has to wait. Changing a single initial data cell
reverses that decision, preserving the earlier transfer dates.

The original 32-bit seed needs no added data for the infinite
chain. The checks below also use finite input patches to test
all four combinations of two operands and arbitrary finite
sequences of timing choices.

## Follow one transfer

Start at the physical site of the completed depth write, on the
tick of that write. At every tick read this neighborhood.

```text
relative site      −1       0       +1       +2
current bit         A       B        C        D
                  target  source   guard
```

When C is high, move the cursor one site east. When C is low,
stay on the current site. This single neighboring bit determines
the path. The cursor changes no cells.

In the frame moving one site east per tick, every cell updates by
XOR with the OR of its next two eastern neighbors. Thus the two
cases give the following physical operations.

| Guard C | Target in the next row | Source in the next row | Path |
|---|---|---|---|
| 1 | NOT A | NOT B | Follow B east |
| 0 | A XOR B | B XOR D | Follow the updated A at the same physical site |

During a wait A and B complement together. Their XOR stays
constant. However long the wait, the new source at the handoff
is exactly the CNOT result **from the original operand pair**.

The old source slot now contains the next guard. Its value is
the original source XOR the wait parity XOR the last D. The
last two terms depend only on the strict eastern continuation.
Changing the incoming source while keeping those cells fixed
therefore switches the next decision between immediate transfer
and waiting. The effect is physical. The high guard blocks
the dependence of the next target on the source at that tick.
A low guard admits it.

## Why the transfers keep happening

Site 31 of the finite patch stays high in the east-moving frame.
A guard high for consecutive ticks forces its next two eastern
neighbors low throughout that interval except possibly the last
tick. A longer interval of constant values forces zeros farther
east. Reaching the high at 31 this way would be contradictory.
So **every** transfer eventually fires. This argument uses the
distance to site 31 to prove termination of a mathematical
search. The one-cell cursor rule does not consult that bound.

Each handoff increases the depth by one and supplies the next
source. The cursor also reaches arbitrarily large physical sites
to the east. Otherwise it would eventually stand still behind
a permanently low guard. The next physical column to the east
then evolves by OR and eventually stays constant too. Two
constant adjacent columns force every column to their west
constant by the invertible left input of Rule 30. This is
impossible because the finite seed's westernmost high continues
to spread at one site per tick. In particular the chain has
arbitrarily late waits as well as arbitrarily late transfers.

## Loading and distinguishing data

For every bound there is a deeper recurring address from the
[depth theorem](../../../Rule30/CouplerStripeSelectBankVoteDepthResult.lean).
All the chains launched from its selected visits remain valid
after any finite patch at or west of that address.

- One independent bit at the address changes the first source,
  preserving the first transfer date and reversing the choice
  for the following transfer at **every** selected visit.
- At any one selected visit, two initial bits suffice for all
  four pairs of the corrected source and the next target.
- For any finite word of n immediate or waiting choices, n
  initial cells suffice. The [compiler](../../../Rule30/CouplerStripeSelectBankVoteFlowEncode.lean)
  sets these in order from east to west. It leaves the earlier
  choices fixed. With the eastern continuation given, the
  choices recover all n initial bits.

Here the first programmed choice concerns the **second** gate.
The first gate's wait depends only on the unchanged eastern
region. Each later decision uses an output generated on the
trajectory. The finite compiler chooses a timing word for one
visit and recalculates the affected prefix. It does not prescribe
the future after that word or select arbitrary branches for
every visit at once.

This supplies local, data-dependent timing along an unbounded
sequence of transfers. A CNOT by itself is linear over binary
digits. No simulation invariant for general programs or return
of these western results to the eastern controller has been
established. The moving cursor is a way to follow the operations
already present in the field. It has no authority to change
the execution.

## Reproduction

[The cursor](../../../Rule30/CouplerStripeSelectBankVoteFlowPath.lean),
[progress](../../../Rule30/CouplerStripeSelectBankVoteFlowMotion.lean),
[the connection to each completed depth write](../../../Rule30/CouplerStripeSelectBankVoteFlowLink.lean)
and [input tests](../../../Rule30/CouplerStripeSelectBankVoteFlowResult.lean)
are proved in Lean.

The [replay](coupler_stripe_select_bank_vote_flow.py) uses the
29-bit word at tick 8192. The scan reaches the depth-seven
payload and completes at tick 8199. A packed compiler selects
an optional patch at −7, −8, ... . An independent light-cone
replay checks the physical gates one tick at a time. With no
additional data the first 1025 CNOTs use 602 eastward moves.

```sh
lake build Rule30.CouplerStripeSelectBankVoteFlowResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_flow --count 1024 --word ''
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_flow --count 256 --word IWWIWIIWIIWWWWII
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_flow
```
