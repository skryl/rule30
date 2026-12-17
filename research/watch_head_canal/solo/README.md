# Solo — one raw occupancy bit, one scheduled alarm

**Choose any one launch in advance.** Every cyclic tag clock in this
construction can expose its occupancy as a single literal low for empty,
high for occupied. On Bobbin, a 32-cell steering port sends that bit to
site 0. Three highs at offsets 0, 1 and 11 detect the first deviation of
the local 137-tick oscillator. The detector tests every tick, with no
supplied address or date.

The **constructor** still needs that address and its actual date. These
are different installations for different choices. This leaves open a
single finite installation that detects the first exhaustion at an
unknown time.

## Why one tap suffices

At command index k put `j = 3k`, `M = 2^(j+1)`. At the moving rank
`j+2`, the bit b at strobe s obeys

    b(s + 2M) = 1 − b(s).

Among the four consecutive samples spaced M apart there is exactly
one cyclic pair 00. Translate the phase by 0, M, 2M or 3M to put this
pair at the empty launch age `2^j` and one M later. A leading zero
now adds 2M to the empty age and a leading one adds 3M, up to multiples
of 4M. Either head makes the contact high. Every remaining tape bit
contributes a multiple of 4M.

The correction uses only phase bits j+1 and j+2. It preserves earlier
contacts and depends only on the clock, independently of the table's
execution and the initial tape. For **any** Fast clock, program, tape
and finite horizon N there is one translation below `2^(3N)` giving
the raw low iff empty at every canonical launch k < N. For all k at
once the pointwise limit also works. The infinite western tail of that
limit is computable with no proved periodicity. After actual exhaustion
the empty launch convention continues to supply arbitrarily late low
samples. Other times can also be low. These moving samples alone do not
authenticate the command sequence.

## What the stationary receiver does

At any chosen tick give site J the bit to send. Immediately to its west
put 32 bits of `0x7b2ec0ce` in increasing significance, preceded by the
period-137 plate aligned at J+116. **Every site east of J is free.**

| Contact | Launch time relative to the sample | Marker position | Motion |
| --- | --- | --- | --- |
| 0 | 136 | J−46 | 19 west per 65 ticks |
| 1 | 5 | J−33 | 1 east per 11 ticks |

For any tick T and installation index n, `Gate.port` sets J to
`19m+46`, with m chosen to align phase and protect site 0 before T.
Increasing n adds 2603 sites without changing either exterior. The
adapter inverts the western part of the rule at initialization. Its
initial contents may depend on the input and T. It preserves the
entire moving half-line from J−T eastward for every tick, including
past T. The Lean theorem `Gate.blind` proves that just the two boundary
column histories **strictly before T** fix all adapter cells. In
particular a change made initially at J+T, the last site in the cone,
leaves the adapter unchanged. The test suite uses that fact to send
opposite values from the same preparation.

For every source row and any replacement of the entire eastern half
starting at J at tick T, the sole relevant bit is the actual value at J.
A high leaves the site-0 oscillator intact for all time. A low replaces
its expected zero by a one at

    T + 136 + 65(m−1) + 39.

This is both the first deviation and completion of the first three-high
pattern. The ordinary construction makes no replacements.

## Exact Bobbin statement

For every finite X/Y word u with a single zero terminator, address k
and distance index n, set T to the [canonical launch date](../unison/README.md)
for k. Derive the physical suffix using the first k+1 phase corrections.
The two exteriors are always the same plate and eastern zeros. The
five-rule table remains loaded. The selected cell is the machine's own
rank 3k+2. The site-0 alarm ever fires iff the tape is empty after k
commands, equivalently iff the raw reader admits no move at that visit.
Addresses beyond a halt refer to the virtual empty visits. The external
reader retains its launch age for whole-tape decoding. Computing the
selected date can require evaluating the source, and the size of the
physical preparation grows with that date.

At address 1 all inputs share tick 768. The single terminator gives the
first high-triple completion at 119438. Both X0 and Y0 remain perfectly
quiet on this installation. The later exhaustion of X0 is missed when
selecting address 1. At address 2 on Y0 the true sample is at 6912.

## Verification

Import `Rule30.WatchHeadCanalSoloResult`. Under
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo`, see
`contains`, `finiteTime`, `simultaneous`, `Gate.Ready.launch`,
`Gate.replacement`, `Gate.localAdapter`, `early`, `selected`, `physical`,
`noMove` and `exteriors`.

```sh
make orbit_fast
python -m research watch_head_canal_solo
python -m research watch_head_canal_solo 0
python -m research watch_head_canal_solo 1 --flip
python -m research watch_head_canal_solo 1 --address 2 --local
python -m unittest discover -s tests -p test_watch_head_canal_solo.py
```

The Python replay is for short runs. The launch ages grow exponentially.
`--local` checks the chosen moving bit and marker direction only.
