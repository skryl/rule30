# A cyclic countdown program with fixed periodic tails

Take any fixed nonempty list of [moving NAND stages](../relay/README.md).
There is a left half-row, independent of the input word, that runs this
list over and over forever. A register from the end of one round is the
actual input of the next round. The left half-row is eventually periodic,
and the right side past the finite input is all zero.

```sh
python3 -m research watch_relay_cycle 5,1 --rounds 6
python3 -m research watch_relay_cycle 5,1 --rounds 6 --change 2
python3 -m research watch_relay_cycle 5,1 7,0 --rounds 3
```

The round count limits only how much of the infinite orbit to inspect.
Doubling it gives a longer replay of the same initial row. The first
example revisits a speed selector every 210 ticks, 80 sites left of
the previous selector.

| Tick | Register site | Register | Count 180 ticks later | Next register |
|---:|---:|---:|---:|---:|
| 0 | 2 | 1 | at least 2 | 0 |
| 210 | −78 | 0 | 0 | 1 |
| 420 | −158 | 1 | at least 2 | 0 |
| 630 | −238 | 0 | 0 | 1 |

The alternation continues for all natural numbers. In a diagnostic
copy, changing only the live one at site −158 at tick 420 empties the
count at tick 600 and changes every later register. The theorem works
at every visit carrying a one and for any fixed depth at least five.

## Closing the left side

Let F be the stage compiler. It prepends the block and command cells
of each stage to an inverse Rule 30 strip ending at a given future
left rail. If two terminal rails agree in their first n cells, F gives
two rails agreeing in their first n+W cells, where W is the total stage
width. Hence the first i+1 cells of the infinite rail Q can be obtained
from i+1 iterations starting at zero. Q satisfies F(Q) = Q exactly.

For total duration T the half-row left of the register comes back
unchanged, translated left by W. Left permutivity makes each sufficiently
distant bit of the initial row a function of the preceding 2T bits in
outward order. Two equal windows imply an eventual period. The transient
length plus period is at most `T+W+2^(2T)`. The period may depend on the
cyclic program. The bound is enormous even for one stage. The generator
uses the column equations directly, without searching for the period.

`watch_relay_cycle.stream` returns successive rail cells, starting at
site zero and going left. It maintains one queue of upcoming cells per
stage and two packed columns of the inverse strip. The closure equation
is checked independently in `tests/python/watch/test_watch_relay_cycle.py`.

## Proofs

Import `Rule30.WatchRelayPeriodic` and open
`Rule30.Watched.Control.Fifteen.Relay.Cycle`.

* `close`, `restore` and `tails` prove the exact spatial return and
  eventual periodicity. The period bound uses
  `Rule30.Diagonal.Packets.Spatial.determines`.
* `fixed` gives a single encoding with those periodic tails for arbitrary
  finite register inputs.
* `again` and `registers` cover every visit of every stage in the cycle.
  `counts` and `rising` describe the one-stage infinite alternation.
* `decisive` proves permanent sensitivity to one live register cell.

The cyclic case has a moving observer and a fixed periodic command
sequence. It supports indefinitely many real rewrites. It does not
supply a stationary exit or a second independently evolving register.
For a prescribed finite train, the separate twelve-cell return in
[the relay construction](../relay/README.md) supplies a stationary 01 test.
