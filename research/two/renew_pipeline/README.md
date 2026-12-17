# Repeated signed arithmetic on written digits

`Rule30.TwoRenewPipeline` constructs an infinite moving stream of jobs.
Each job supplies an ordinary unsigned binary operand, a width and three
branch bits. The entering packet chooses INC or saturating DEC. Rule 30
writes that answer and subtracts one from it. A zero branch selects the
sign used by the next job. Neither the selected signs nor either set of
output digits are needed to build the western tape.

For example, start with DEC and supply 1. It becomes 0, and a policy
that sends zero to DEC keeps the sign. Toggle a newly written high bit
of weight 32 just before the second subtraction. Rule 30 now writes
31, clears the zero flag and sends INC. Under the conditions below,
all later zero decisions and all later signed answers change on the
same future tape.

## Physical layout

A turn takes 13 ticks and moves six sites west. Relative to the start of
a job with one low and `k` high input bits, a digit starts at turn 0 for
the low bit, and at turn `4 + 8*i` for high bit `i` (weight
`2^(i+1)`). One more high digit, fixed to zero, absorbs positive
overflow. A two-turn router follows. The total is `14 + 8*k` turns.

For each digit, take the origin at its starting position and date.

| Local time | Site | Observation |
| --- | --- | --- |
| 0 | −1 | Raw operand bit |
| 3 | +2 | First signed output bit |
| 3 | +3 or +4 | OR of these cells gives the second borrow in |
| 4 | +3 | Second output bit |

The bit at time 3 and site +2 is the left input of the next Rule 30
update. At time 4 and site +3 the output is its XOR with the borrow.
`Pipeline.consume`, `unit` and `higher` prove this relation.
`Active.read` identifies the first word and the entire second word with
arithmetic transforms of the observed data. Subtraction uses width
`k+2` throughout. The terminal packet's site 2 marks negative wrap and
the OR of sites 3 and 7 marks a saturated signed answer of zero.
`View.Live.correct` shows the two decoded numbers are the signed
answer and its saturating predecessor. The raw second word is the
modular predecessor even on zero.

The policy's three bits select DEC on negative wrap, exact zero and
positive, respectively. An unset bit selects INC. The two commands are
`route policy` and 140453. Complementary policies differ in a single
bit of the first command. `Ready.relay` sends the next packet using the
actual classification and `Ready.correct` proves the arithmetic and
policy law on each job.

## Persistence and its limits

`Active.used` proves a one-cell change of a first result immediately
changes the corresponding second result. `Active.changed` and
`Ready.revised` retain the full future supply on that trajectory.
The second subtraction acts on the changed first word in all four
carry modes. If a first borrow has reached the changed place, that
first digit toggles and its higher digits stay fixed. In the other
modes the resulting first word equals the signed computation on the
correspondingly toggled input, including any propagated carry.
The initial negative-wrap flag is preserved in all cases.

`Pipeline.persistent` takes a computably encoded, ultimately periodic
job stream. The first job is DEC of 1 with policy 3, with any padding
that includes the chosen high digit. For every later job, the operand
may be 0 or 1 with arbitrary padding and the policy may be 3 or 4.
Policy 3 preserves the live sign on these operands, and policy 4
reverses it. The two runs thus make opposite zero decisions and write
different first values at **every later job**. The two second values
sum to that job's operand. The edit to high digit `i` is at absolute
tick `13*(4+8*i)+3` and site `2−6*(4+8*i)`. `Ready.lasting` also
allows an earlier prefix before the triggering job.

For unrestricted streams, `execute` and `Ready.future` give the
ongoing computation, with no bound on individual operand widths.
`compiled` supplies a finite encoding when jobs repeat after a prefix,
using [the computable exterior construction](../five_device_period/README.md).
The search bound can be enormous even for one repeated job.
Only a finite packet recirculates from job to job. Both magnitudes
are computed on physical digits inside a job. The next fresh operand
still comes from the programmed tape. Repeated arbitrary updates to
two retained unbounded registers remain open.

## Reproduction

- `lake build Rule30.TwoRenewPipeline`
- `python3 -m unittest discover -s tests -p 'test_two_renew_pipeline.py'`

`two_renew_pipeline.replay` constructs the required finite prefix
directly and evolves one raw Rule 30 cone, including the optional
one-cell edit. It never evaluates the branch function to construct
the next packet. The tests cover all policies, every high place for
all four-bit operands and both signs, and 18 successive decisions
after one changed digit. They sample finite prefixes and leave the
infinite recurrence to the Lean theorems.
