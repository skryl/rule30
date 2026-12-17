# A chain of Rule 110 gates with three replaceable physical inputs

Each gate uses three ordinary cells of a Rule 30 orbit. For **every**
way of changing their values, including all eight triples, the output
cell gives the local Rule 110 answer to the replacement values. The same
cell is the first input of the next gate. The rest of the control tape
survives every substitution.

An ordinary run needs no changes after initialization. It starts with
A and an input stream of pairs B, C. On each round the station computes
`A = Rule110(A, B, C)`. Only A comes from a previous computation.
An unbounded network of Rule 110 cells would need a way to generate
and route the other two input streams from earlier outputs as well.

## Watch the contacts

At round k the clock is T = 26k and the origin is J = −17k.

| Event | Tick | Site |
| --- | ---: | ---: |
| A, the incoming result | T | J+11 |
| B | T+9 | J+1 |
| C | T+21 | J−9 |
| Answer, also A of the next gate | T+26 | J−6 |

The station is the 12-bit word `144 + 2048*A`, least significant bit
first. A 23-cell command on the west takes 13 ticks to produce a 15-cell
intermediate word ten sites west. It is `7718061` for B=0 and `7673154`
for B=1. The next 20-cell command takes 13 ticks to form the answer
station another seven sites west. It is `368343` for C=0 and `375418`
for C=1.

The intermediate word is 30217 when B is low. This is enough because
Rule 110(A, 0, C) equals C for either A. When B is high, the word is
6153 or 22537 according to A. The last command then gives the bit
at index `4*A + 2*B + C` of 110. No external observer performs this
lookup to obtain the physical answer.

## Run an ordinary orbit or a diagnostic intervention

```sh
python -m research forward_loom_braid_chain110 101001110
python -m research forward_loom_braid_chain110 01111111111 --replace 1--
python -m unittest discover -s tests -p 'test_forward_loom_braid_chain110.py'
```

The first bit is A. Each subsequent pair gives B then C. The first
example computes on inputs 101, 100, 011, 110 and emits 1, 0, 1, 1.
The second begins with the repeating pair 11, which complements the
previous answer forever. Replacing only the first A changes every
later answer on that same program.

```python
from research.forward_loom_braid.chain110.forward_loom_braid_chain110 import replay
print(replay("01111"))
print(replay("01111", replace={0: "1-0", 1: "-0-"}))
```

A dash leaves that pin alone. The modified runs are causal tests. They
sample each input before replacement, then follow the physical orbit
to the next contact. The replay uses the fastest available runner and
checks the full station, both commands and the intermediate word.

## What the proofs cover

The Lean files `Rule30/ForwardLoomBraidChain110*.lean` use namespace
`Rule30.ForwardLoom.Braid.Chain110`.

- `Gate` and `Turn` verify the two commands, their guards and all
  substitutions over arbitrary eastern continuations.
- `Pins` proves `substitute` and `cell`. A change to A cannot change
  the pre-write B, and changing A or B cannot alter the pre-write C.
  The output depends on the three assigned values exactly as Rule 110.
- `Series` proves `Plan.runAll`, `Plan.observe` and `Plan.replaced`.
  An arbitrarily long suffix of the original program still works
  after a substitution.
- `Period` proves a finite n-round patch fits at sites −43n through 11.
  Eventually periodic input pairs give an eventually periodic western
  tail independent of A, with period potentially dependent on the pairs.
- `Reuse` proves all-round diagnostic substitution and indefinite causal
  retention on the complementing program.

The gate can be reused indefinitely along one moving line. It still
has one result register and two preloaded streams. This is a serial
computation. Rule 30 universality and a universal intrinsic halt
detector remain open.
