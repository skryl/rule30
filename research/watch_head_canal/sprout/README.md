# Canal Sprout

Use one cyclic program `(ε, 1, 01010101, ε)` and mark phase 3 when
the head is 1. The six supported tapes are `a00`, `a01` and `a10`,
where `a` is a bit. Three independent cells hold the original tape.
A fixed detector reads `01` at sites 0 and 1 on every ordinary tick.

| Tape | Second launch | Third launch | Fourth launch | First report |
|---|---:|---:|---:|---:|
| 000 | 6 | 54 | empty | never |
| 001 | 6 | 54 | 14,180,208,822 | never |
| 010 | 6 | 6,166 | 6,550 | 3,411,939 + 129n |
| 100 | 2 | 50 | empty | never |
| 101 | 2 | 50 | 14,180,208,818 | never |
| 110 | 2 | 6,162 | 6,546 | 3,411,718 + 129n |

On `a10` the second command changes `10` to `01`. The third skips
the old zero. The fourth sees the newly written one. Both positive
orbits report only after this launch. They use the same physical
tap, at different dates.

On `a01` the third command writes `01010101`. After `3+4m` commands
the phase is 3 and the tape is `m+2` copies of `0101`. Each lap
adds another copy. The clock continues executing raw commands
forever and the physical detector stays silent. Its western lock
is established before the fourth launch. The detector does not
inspect those later commands individually.

## Installation

Choose any `n ≥ 0`. Set `B = 41(26244+n)` and `q = B−2367`.
The patch begins at `41n+1` and is 1,073,690 cells long. Use
the period-533 Canal wall on the left and zeros on the right.
The upper 54 sites start at `q`. Put the low bit at the low site.

```python
0x3542D112870C6E | (a << 42) | (b << 35) | (c << 30)
```

All three data pins agree with the corresponding physical launch
bits. Add `q+t` to each offset for the site at ordinary tick `t`.
The clock has period two above offset 44. The nine raw program
bits appear at tick one starting at offset 45. The generated tap
on both positives has offset 20.

The common western construction uses 23,812 sites of the period-137
plate, followed by the 42-bit marker `0xaa9c7f2a`, immediately
before the upper word. Compute the inverse on its west using the
fixed reference `010`. At tick 26,227 the terminal target is the
phase-nine Canal wall through `B`, followed by `10110`. A positive
packet begins at station `B−41` at tick 26,592 for `010` or 26,371
for `110`. Each step of 41 sites west costs 129 ticks. All four
ordinary negatives reach permanent locks. The detector receives
no time input or reset.

## Diagnostics

On either positive, each of the following independent one-cell
edits prevents all future reports. It also leaves the generated
tap low at the intact fourth launch and excludes every marked
parse there.

* Flip the second input at the second launch.
* Flip the third input at the third launch.
* Flip the newly written tap at the third launch.
* Flip the marked tap at the fourth launch.

In each of the first three experiments, a second edit restoring
the high at the fourth launch still leaves the detector silent.
A pair of high or low samples alone cannot explain the decision.
At offset 20 on ticks 6,546 and 6,550, the silent `100` has the
same pair `01` as the positive `010`. The silent `000` shares
the pair `10` with the positive `110`.

Flipping the low level at the *other* positive's date gives a
report at 3,411,718 + 129n on both inputs. For `010` this earlier
intervention even destroys the intact marked parse four ticks
later. Edited rows need not encode valid computations. These
diagnostics do not establish an arbitrary-time parser.

## Verification

Import `Rule30.WatchHeadCanalSproutResult` and open
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout`.
Use `works` for source, raw observer and stationary alarm agreement,
`functional` for unique state labels, `moves` and `positive` for the
actual generated marks, and `unbounded` for arbitrarily many raw
moves and unbounded tape length on the same silent input. Theorems
`alias`, `offDate` and `offDateLimit` give the diagnostic limits.

The claims cover exactly the six specified triples. The western
preparation is shared across them. The number of commands before
a positive is fixed. Only the transmission distance and the
negative computations are unbounded.

The strip replay uses the Lean initial numeral and checks the raw
bits, physical launches before release, terminal western target,
and regenerative packet or lock. It applies the proved propagation
time for the remaining western distance.

```sh
python -m research watch_head_canal_sprout_strip 010
python -m research watch_head_canal_sprout_strip 110 --extra 7
python -m research watch_head_canal_sprout_strip 001
```

### Replay from the entire initial row

The [full replay](watch_head_canal_sprout_full.py) constructs the
1,073,690-cell patch using the native inverse. Its last 52,454 cells
before the 54-cell input field agree bit for bit with the independently
checked Lean preparation. The short replay checks the input and
generated contacts, then follows the outermost intact station to
a launch or lock. With `--scan`, it checks sites 0 and 1 directly
at every tick, including tick zero. There is no imposed contact
time or supplied boundary during the scan.

```sh
make preload_fast orbit_fast
python -m research watch_head_canal_sprout_full all --preview
python -m research watch_head_canal_sprout_full 010 --edit cross --scan
python -m research watch_head_canal_sprout_full all --scan
```

The AVX-512 run with n = 0 checked all 22 trajectories through the
first report or tick 3,411,939. In addition to the two ordinary hits,
both `cross` edits first reported at 3,411,718. All other runs stayed
quiet through the horizon. Each output includes the SHA-256 hash of
the finite patch. The all-time claims use the Lean proof.
