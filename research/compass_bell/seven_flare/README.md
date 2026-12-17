# Flare

A generated command reaches Spark after an arbitrary delay. Both
outcomes start with the same live eastern word and the same two
periodic tails. For each nonnegative integer `m`, one bit `b` decides
whether the stationary detector ever fires.

| Input | Generated phase-zero visits before first mark | Physical ticks with word `001011` on sites −2 to 3 |
| --- | --- | --- |
| 0 | Infinitely many, no mark | None |
| 1 | `m+1` | `15*m + 28 + 30*k` for all `k ≥ 0` |

The ordinary Rule 30 run is autonomous from time zero. The six-site
word is tested on every tick. The ordinary marked binary CTS also
runs autonomously. Its unbounded gaps between visits have no effect
on when the physical observer checks its six sites.

## Preparing the delayed command

Set `d = 15*m+11`. Start from the dormant Spark preparation advanced
four ticks. At time `d` this baseline is in the Spark waiting phase.
The desired row at time `d` is the baseline with site zero XORed
with `b`. To get the initial row, use left permutivity to reconstruct
the western prefix. In each backward step a known center and right
bit determine the previous left bit from the new center bit.

`Fuse.fit` proves exact equality of the entire arriving row with
the desired row, plus agreement strictly east of `-d+t` at every
earlier time `t`. When `b = 1`, site `-d` is the rightmost initial
difference. Farther western cells can also differ. When `b = 0`,
the whole initial row is the baseline. Thus the one-site switch
at arrival requires no later intervention.

`Fuse.Fixed.iterate` tracks the western rail through every inverse
step. `Fuse.code` takes `b` followed by `m` zeros. It writes from
`-286*d-4` through 156, with Spark’s fixed western period of 2145
and a blank eastern tail. `Fuse.before` checks silence right up
to arrival, including the two ticks when the front is already
inside the detector. `Fuse.exactTimes` gives the table above.

## Binary source

One fixed 260000-phase program uses the Quay scanner with a holding
shift register. The initial frame has `d` tagged flags, a tagged clock
digit and the entire positive-indexed physical word with a single tag
at site 3. Only the leading flag has value `b`. By `Flare.oneHot` the
two initial binary tapes differ by moving the one in a single token.
In the supplied implementation the offsets are 930 and 945.

Every scanner epoch holds the first flag and copies each flag
into its successor. At time `t`, flag `j` is `b && (j ≤ t)`.
The last flag chooses the next site-zero bit from the dormant
and active clocks. All positive sites update by Rule 30. The
clock output and each live positive bit agree with the physical
orbit, including in the indefinitely silent case.

* `Flare.everyTick` gives strictly increasing binary indices
  `h 0 = 0, h 1, ...` for consecutive physical ticks. A mark occurs
  in `[h t, h (t+1))` exactly when the physical detector fires at
  `t+1`. Every scheduled visit produces a real one head, with no
  other mark in the interval. The head arises after at least the
  entire starting tape of that epoch has been consumed, which
  takes at least `2^t` binary steps by `Flare.generatedEpoch`.
* `Flare.delivered` identifies the actual contents of each such
  binary frame. It relates the flags, site zero, all positive
  sites and the next issued clock digit to that same orbit.
  `Flare.arrival` gives the whole-row one-site switch.
* `Flare.station` gives the ordered visit indices `j n` beyond
  exhaustion of the original tape. At each one, phase 0 or 1
  records site 3 at physical tick `15*n+13`. Every binary mark
  occurs at such an index. The next visit is more than
  `2^(15*(n+1))` binary steps away.
* `Flare.edited` admits the separate Quay appendant and site-3
  diagnostic after activation on the true branch. No edit occurs
  in the ordinary theorems.

`Flare.requests` equates marked reachability with physical detection.
The scanner itself stays live by `Flare.live`. As a separate endpoint
corollary, `Flare.exhaustion` and `Flare.unique` give empty-tape
halting and a unique final one in the standard [Drain](../../general/drain/README.md)
compilation exactly on the detected inputs. The full-word
correspondence concerns the original marked scanner. The input
decision is the leading bit, so this example supplies a delayed
switch and a recurring stationary observer for one restricted family.

## Replay

```sh
python -m research compass_bell_aperture_seven_flare 2 1 --visits 8
python -m research compass_bell_aperture_seven_flare 2 0 --visits 8
python -m research compass_bell_aperture_seven_flare 1 1 --visits 4 --timed
python -m unittest discover -s tests -p '*seven_flare*'
```

The two evolutions are computed independently. Replay checks the
clock and complete positive word every tick, then compares the
physical alarm against the generated ticket. The timed option
counts binary steps. Tests also compare literal scanner passes
with the faster epoch calculation, check both fixed tails and
verify exact one-site arrival inside a finite cone. The all-time
claims are proved in `Rule30.CompassBellApertureSevenFlare`.
