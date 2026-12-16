# Three asynchronous readings for the eight-phase Track clock

Take command `k = 4j+2` of the [Quiet reader](DOUBLE_RELAY_BOBBIN_TRACK_QUIET.md).
The reader already has an elapsed time and an absolute tail index from
the first `k` command bits. Freeze those two external counters. Three later
single-cell readings suffice, with no further commands needed between them.

**All three cells are low exactly when the source is empty by command
`k+6`.** This holds for every nonempty Track payload and every initial
Track word. Once all three are low at an aligned test, every later test is
low, even off alignment. One can skip arbitrarily many earlier tests or
individual sample slots. The observer need never decide whether the queue
is empty to schedule a sample.

## Why ten bits suffice

Track records have commensurate lengths. `Tight.Good` carries a residue
`d` that increments on lows and resets to `(d+1) mod 4` on highs.
At every occupied command, `d = k+1 mod 4`. A high requires `d ≤ 12`
and exhaustion requires `d ≤ 9`. At an aligned command `d ≥ 3`, so ten
zero digits force the rest of the queue to vanish within six commands.
Independently, `Trio.Spaced` supplies six lows after every high. If only
six commands remain, there is no high left.

The first three digits contain at most one high. If those three vanish,
the next seven digits also contain at most one high. This is the only
promise needed by the probe calibration.

## Calibration on the adjacent pair

Let `f(i)` be the bit on ray `tap(k+1+b+d)` after
`2^(k+1+b) i` ticks of the reference pair, in the moving frame.
It satisfies `f(i+2^d) = !f(i)`. Search the first 96 shifts for a
`0,1,1` run when `d` is 2 or 5. Such a run exists because a change
followed forever by changes would contradict the even anti-period.
The anti-period also guarantees a high at shift `2^d` from this low.

The far ray uses `b=5, d=4`. There is a low with highs at relative
offsets 2, 4, 16 and at least one of 8 or 1. To prove this, normalize
the even subsequence to start with `0,1,1`. Failure forces two more bits
of the sixteen-bit half-cycle. `TrioShift` rules out all remaining
eleven-bit assignments by kernel reduction. The replay also checks all
65,536 half-cycles independently.

| Probe | b | d | Positions covered |
| --- | --- | --- | --- |
| First | 0 | 2 | 0, 1, 2 |
| Middle if the far ray covers 8 | 3 | 2 | 3, 4, 5 |
| Middle otherwise | 3 | 5 | 3, 4, 8 |
| Far | 5 | 4 | 6, 7, 9 and either 8 or 5 |

With calibrated shift `i`, put `z = 2^b i`. For slot `r` the exact
spacetime point is

```
t = elapsed + 2^k (8189 + 2z + 8192r)
x = t + tap(k+1+b+d)
```

The three slots are `a`, `a+1+b'`, `a+1+b'+1+c` for arbitrary
nonnegative miss counts `a,b',c`. Their order follows from `z < 4096`.
The slot displacement is a multiple of every probe period.
Adding the missed-command delay of the Quiet reader to the first slot
preserves all results and leaves the probes after the delayed read.
The shifts, ray indices and slot offsets are fixed independently of the
observed data. Only the common elapsed time uses prior command bits.

## Scope and replay

`Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio.threshold` proves the
three-low equivalence. `stays`, `reports` and `script` give persistence,
arbitrary retries and the fixed interpreter specialization. This remains
a moving observer with externally updated counters, large calibrated
waits and a program-dependent scheduling rule. The orbit has blank
exteriors. The three probes do not turn the command reader into a
stationary autonomous detector.

```sh
python3 double_relay_bobbin_track_quiet_trio.py
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_quiet_trio.py'
lake build Rule30.DoubleRelayBobbinTrackQuietTrio
```

The small harness replays levels through 20 on an exact 128-ray strip.
By default it removes complete periods of that observed band.
`literal=True` runs every tick. One direct test begins at a fresh
phase-four opening on the final twelve-digit Y0 record. Two commands
later the three probes read `101`. Six commands after the opening they
read `000` at `(t,x) = (524661,524635), (1050613,1050573),
(1589237,1589195)`. A separate test starts from ordinary encoded words.
