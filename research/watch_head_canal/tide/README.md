# Canal Tide

The protected [Sluice](../sluice/README.md) inlet also works
for a nonregular promise on the 14-phase SparseTag program. The
time of the first marked launch can vary over many full generations
at one total input length. Every positive has a one-cell veto at the
actual moving mark. All negatives keep executing and writing forever.

## Inputs

The active letters U, D and E use one-hot 14-bit frames with the one
at offset 7, 1 and 10 respectively. The fixed tag table is

```text
(ε, D, ε, ε, ε, ε, ε, U, D, ε, E, ε, ε, ε)
U = 1000000
D = 0100000
E = 0001000
```

Each active frame writes exactly one seven-bit letter. The marked
command is phase 3 on a 1. Start with any binary prefix. Write each
prefix bit `x` on a neutral frame `x01` followed by eleven zeroes.
Its phase-0 and phase-2 commands append nothing. They are ordinary
commands in the tag computation. Then choose one of the two
equal-length active bodies below, for any `s ≥ 1`.

| Case | Active frames | Behavior |
|---|---|---|
| Unequal | `U^(3s) D U^s E` | First marked command on a generated 1 |
| Equal | `U^(2s) D U^(2s) E` | Unboundedly many writes and no mark |

These are the two Ratio promises. Moving the delimiter changes
the answer without changing the length or multiset of letters.
No regular language separates the two cases for a fixed neutral
prefix. The statement stays true if `s` must be a multiple of any
given positive number.

## One length, many generation counts

Fix a prefix length `r` and a maximum number of full halvings `D`.
For every `0 ≤ d ≤ D` choose `s = 2^d` and extend the prefix with
`4(2^D−2^d)` neutral zero frames. This gives one common input length
`N = 14(r + 4·2^D + 2)` in ordinary binary symbols. On unequal
inputs, after loading, each full pass halves both arms. The first
mark occurs after exactly `N + 56·2^d + 14d + 3` raw commands. The
generated tape at the mark is always `10000100000`.

With `r=3`, prefix `010` and `D=3` all eight source cases have
518 bits. The four positive command counts are 577, 647, 773
and 1,011. The paired negatives have no marked launch. Varying the
three prefix bits gives 32 different positive contact times and
sites. More generally, at least `(D+1)2^r` distinct contacts use
one finite interval, one receiver, one release tick and one report
tick for that length.

## The physical test

The installer reads the neutral prefix and remaining length for
timing and placement. The active word enters through its actual
launch rank. The two possible bodies have the same alignment,
address and appointment. The positive tap at that instant is the
head of the first marked tape on the live period-`2^28` clock.
The negative row has no nonempty parse at any address at that
instant. Its underlying Queue continues along other launch times.

At contact every site strictly west of the tap agrees with the
idle Sluice orbit. The moving frontier carries that one bit west
across zeroes to a fixed pin. An arbitrary fresh suffix strictly
east of the frontier on each tick has no effect on the report.
Flipping the occupied tap removes all marked parses on the launch
row and suppresses the stationary event forever. On the equal
input the same one-cell edit causes one report. This reversal
also works everywhere along the flight.

The fixed 65-site detector reads ordinary cells −64 through 0.
The proof gives a positive-duration simulation, uses no external
detector clock and covers every tick. Its release time is
`2^(24(deadline(N)+N+3)+65)`, with SparseTag's general source
bound `deadline`. The physical interval is enormous.

The encoder still computes an appointment from the neutral prefix
and remaining length. The theorem concerns the displayed promise
and a single prepared contact per installation. A receiver for an
unknown first marked position on general tag inputs remains open.

## Verification

Import `Rule30.WatchHeadCanalTideResult` and open
`Rule30.SparseTag.Tide`. Theorems `works`, `veto`, `continuing`,
`robust`, `reversal` and `inseparable` cover the stationary event,
its causal checks, the perpetual writing companion and the
nonregular promise. Use `descent`, `batchAt` and `unique` for the
equal-length construction.

The Python check runs the source, verifies its launch arithmetic
and checks the negative rank residue. Lean proves the full Rule 30
behavior without a numerical simulation at these time scales.

```sh
python -m research watch_head_canal_tide 010 3
python -m unittest discover -s tests -p 'test_watch_head_canal_tide.py'
```
