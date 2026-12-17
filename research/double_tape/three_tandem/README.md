# The next debit consumes the actual written word

Two binary subtractions share **one copy of the operand**. At each bit
the first difference is literally the left input of the next Rule 30
update, which computes the second difference. Both borrows reach the
next digit. A trit transports the two remaining borrows between blocks
of up to eight bits. The width and number of blocks are arbitrary.

A single stationary detector can test X = 0 or X = 1. Changing only
site −2 in the initial row switches between those tests. On either
accepting computation, changing **any one digit of either written
word** prevents every detector hit in the complete modified trace.

Import `Rule30.DoubleTapeThreeTandemFinite`. The main namespace is
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bank`.

## Local arithmetic

Write B and C for the incoming borrows. The packet states for
BC = 00, 01, 10, 11 are 3, 4, 0, 1 respectively. Bits 3 and 7 of
the packet are B and C. A digit d supplies one of two 19-bit commands
164146 or 426290, differing at bit 18 alone. The remaining commands
are 140453, 140453, 161768 and 140453. Each takes 13 ticks.

For digit i of a block, put t = 169 + 65i and x = −80 − 30i relative
to the payload launch. The following are literal samples.

| Tick | Site | Value |
|---:|---:|---|
| t | x − 1 | d |
| t | x + 3 and x + 7 | B and C |
| t + 3 | x + 2 through x + 4 | e = d XOR B, 0, C |
| t + 4 | x + 3 | e XOR C |
| t + 65 | x − 27 and x − 23 | B AND NOT d, C AND NOT e |

The second write uses e XOR (0 OR C). The raw e in this expression
is the first write from the preceding tick. See
`Two.Feedback.Five.Tandem.digit` and `Tandem.Trace.digit`.
Each limb of one through eight bits fits the 5758-tick
[stationary device loop](../three_borrow/README.md).

## Across stationary returns

At entry trit 0 enables only the second debit, trit 1 holds both,
and trit 2 enables both. For total width W, write X for the raw
operand, A and D for the two sampled difference words, and B₀ and C₀
for the initial enables. `finite_words` and `finite_equations` prove

```text
A + B₀ = X + 2^W B
D + C₀ = A + 2^W C
```

B is set exactly when the first debit is enabled and X = 0. C is set
exactly when the second is enabled and A = 0. After the first digit
the two borrows cannot both be set. The return trit is 1 for B alone,
0 for C alone, and 2 for neither. These three cases recover the initial
borrows of the next limb exactly. The procedure never supplies another
copy of any digit. The same construction supports infinite limb
streams in `Bank.words` and `Bank.handoff`.

The [reporting guard](../three_report/README.md) is silent at
intermediate returns, including any number of visits to trit 0.
For N positive limbs the fixed 8082-site detector can fire only at
14646N ticks. `finite_once` gives the following entire alarm traces.

| Starting trit | First write modulo 2^W | Second write modulo 2^W | Hit at 14646N |
|---:|---|---|---|
| 0 | X | X − 1 | X = 0 |
| 1 | X | X | Never |
| 2 | X − 1 | X − 2 | X = 1 |

`finite_pin` proves that the first and last rows of this table use
identical initial data except site −2. `physical` gives an Encoding
with one period-101 west exterior and a blank east exterior.

## A one-site causal test

When the detector fires, every first write is zero and every second
write is one. Changing a first write to one changes the very next
Rule 30 update, suppressing the second borrow. Changing that second
write alone complements the live second borrow. In both cases
the remaining input stays available, the rest of the tape runs on
schedule and the detector stays silent forever. `finite_suppress`
covers every limb, digit and choice of write, including times after
the last command. The intervention is only a test of causality.

For X = 1 at width 11 the two limbs take 29292 ticks. Trit 2 gives
A = 0, D = 2047 and a hit. Toggle the first write of bit 5 and the
sampled words become 32 and 31, with no hit. The initial row still
has X = 1.

```sh
lake build Rule30.DoubleTapeThreeTandemFinite
make preload_fast orbit_fast
python3 -m research double_tape_three_tandem
python3 -m unittest discover -s tests -p test_double_tape_three_tandem.py -v
```

This is a pipeline of two modular debits. The second begins before the
first has finished. An arbitrary later command still needs an input
word supplied in advance. General reuse of both unbounded registers
remains open.
