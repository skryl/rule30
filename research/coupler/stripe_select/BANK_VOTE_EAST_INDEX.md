# An arbitrary answer word selects the next scan

At every sufficiently late selected launch, a word of any prescribed
even length can choose the very next address. This includes every
word, every position of its first difference from a common reference,
and a separate destination for full agreement. An independent
terminal data bit is read and complemented on agreement.

The construction keeps the [earlier selections](BANK_VOTE_EAST_ROUTE.md)
and every answer used to choose them. All variants have the same
receiver tick. They differ only in the finite initial configuration.

## Operation

Fix n and any [finite eastern input](BANK_VOTE_EAST.md). Take a
sufficiently late source at time S with payload depth D. The
[uniform transfer bound](BANK_VOTE_EAST_STRIP.md) gives a threshold
depending only on n. Write W for the 2n actual answers delivered at
depths D to D + 2n − 1, starting with the source's own answer.
These are physical outputs with potentially different delivery dates.

One reference R is fixed for the source. To specify it, choose a
comparison row agreeing strictly east of the source payload that
has blank candidate cells at 4S through depth D + 2n. R is the
corresponding sequence of answers. The comparison row is used to
define the encoding and verify the result. The live operation sees
only the adjacent cells on its own trajectory.

Set one further answer at index 2n to the opposite of the comparison
row's answer there. Let k be the first difference of W and R, taking
k = 2n when the two supplied words agree.

```text
First accepted time         4S
Marker depth                D + k
Selected payload depth      D + 2 + 2⌊k/2⌋
Terminal payload depth      D + 2 + 2n
```

Both operands of the deciding gate, and the whole supplied word,
arrive before 3S. A pair moving west from the launch at 4S detects
the first failure. Its side determines the low bit of k. The
receiver's one-tick Rule 30 write is exactly the next chain's
first answer. If the terminal payload holds c, full agreement
gives the answer NOT c. Every possible address in the table is
attainable with either c.

## Proof and scope

- [Compilation](../../../Rule30/CouplerStripeSelectBankVoteEastIndexCompile.lean)
  fixes one literal initial cell per answer, in order. The initial
  patch spans 2n + 3 sites including the additional answer and
  terminal data. Each new setting keeps the answers before it.
- [Decoding](../../../Rule30/CouplerStripeSelectBankVoteEastIndexDecode.lean)
  holds for arbitrary western continuations producing the same first
  difference. There is no need to supply a receiver address to the
  scan.
- [The serial test](../../../Rule30/CouplerStripeSelectBankVoteEastIndexResponse.lean)
  checks that the moving pair survives through the last nonterminal
  slot. This occurs exactly on agreement.
- [The main theorem](../../../Rule30/CouplerStripeSelectBankVoteEastIndexResult.lean)
  covers every finite eastern word, all n, all selected source
  indices beyond a common threshold, and all answer words at each
  of those sources.

The [literal comparison](../../../Rule30/CouplerStripeSelectBankVoteEastIndexLiteral.lean)
is important for interpretation. The first differing answer occurs
exactly at the first differing initial cell relative to the comparison
row. The comparison therefore preserves the length of the common prefix. The
compiler can calculate the initial bits from the requested answers,
which already specifies the choice. No general procedure for using
the operation repeatedly on newly generated logical words has been
established. The observer still identifies the source and candidate
ticks.

## Native replay

On input `01111`, at S = 131072 and D = 17, the four-answer
reference was `0111`. All 16 words and both terminal bits produced
the predicted next scan at 524288. For length 16, one word per
first-difference index plus full equality, each with both data
bits, exercised every marker from depth 17 through 33. At the
second selected source S = 524288, D = 27, the two-answer
reference `10` gave marker depths 27, 28 and 29 across six
trials, keeping the preceding ten consumed answers and their dates.

The [replay](coupler_stripe_select_bank_vote_east_index.py)
prepares initial values using temporal columns and then runs each
row independently in the native runner. The small test cases are
far below the sufficient uniform threshold. Timing and ordering
are checked directly in each.

```sh
lake build Rule30.CouplerStripeSelectBankVoteEastIndexResult
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_index --pairs 2 --all
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_index --pairs 8
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_index --step 1 --through 2097152
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank_vote_east_index
```
