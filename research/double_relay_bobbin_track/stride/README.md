# One fixed progression of halt tests

The [eight-rule compiler](../overview/README.md) needs just
three raw head bits per test. **The first test and the spacing between
all later tests are known before the run.** Let n be the number of
binary X records in the initial input and L the number of bits in the
fixed payload P. Number cyclic tag commands from zero.

```text
j(r) = 40n − 30 + 8(L − 1)r       r = 0, 1, 2, ...
read commands j(r), j(r) + 10, j(r) + 20
```

All three highs mean the first empty command is exactly j(r) + 30.
On compiled inputs every halt gives exactly one such successful test.
[Fixed](../../../Rule30/DoubleRelayBobbinTrackStrideFixed.lean) proves this for
the universal eight-rule interpreter, where successive tests are at
least **18,014,399,046,352,888 commands apart**. The test interval is
constant across all programs and inputs. It can be obtained directly
from the phase-5 appendant length by subtracting twelve.

These are **command indices**. The moving reader still has to find the
Rule 30 sites and tick dates. A general physical source that delivers
the three bits automatically remains open.

## Accounting for the spacing

At the start of a binary sweep with phase bit p and width n, assign
a reserve of 20(2n−p) commands. In a phase-one sweep let v count all
ones and u count the ones selected at odd indices. In a phase-zero
sweep take both counts to be zero. Then

```text
raw cost                   = 20n + 8(L−1)v
raw cost + next reserve    = current reserve + 8(L−1)(5u+v)
```

One long appendant adds 8(L−1) commands on this sweep. Selecting it
also adds L−1 binary records to the next sweep. Each contributes
forty to the reserve. The phase bit accounts for rounding when the
width is odd. Summing
[the identity](../../../Rule30/DoubleRelayBobbinTrackStride.lean)
through exhaustion gives the exact first empty date

```text
H = 40n + 8(L−1) Σ(5u+v).
```

The sum explains which test will succeed. The tester never needs
to evaluate it. The [terminal path](../three/README.md)
on compiled inputs gives three highs starting at H−30. Conversely,
[the phase-two proof](../../../Rule30/DoubleRelayBobbinTrackStrideExact.lean)
shows that **every** triple starting at phase two has this exact date.
Its first high is in a Y generation. The next high has to be in an
X generation of fewer than sixteen cells, thus a singleton.
The phase and offset force X(0) in phase four. It empties twenty
commands later.

The accounting and exclusion of false triples hold on any binary input
and any nonempty P. Completeness uses the compiled terminal path.
An arbitrary word can exhaust without the three highs, as X(1) does
for P = `00100`. L = 1 gives only one distinct test date.

## A physical pair with a common schedule

The [rearming Flare gate](../../flare/track_coincide/README.md) takes one triple
per active frame. Here A receives the first head, B the second and C
the third. Frame i starts at T = 11i. For a = 120 + 143m use the
unmodified Rule 30 bits at (a+6,T), (a+6,T+1) and (a+2,T+5).
Spacers require only A = 0. [Strobe.universal](../../../Rule30/FlareTrackCoincideStride.lean)
proves the fixed compiler iff **conditional on delivery**. Repeated
requests are allowed.

[Two autonomous patches](../../../Rule30/FlareTrackCoincideStrideBoard.lean)
satisfy the delivery interface for P = `00001`. Write the patch
least significant bit first starting at a, with the Flare pattern
to its west and zeros to its east. Copy the central input letter
literally to a+12. No other site changes. The common request frames
are 5, 6, 8, 10, 11, 16, 18 and 24, then every frame from 25 if the
station remains armed. The digit in the table is A + 2B + 4C.

| X input | Patch | Request digits through catch | Empty command | First 00 at site 2 ends, m = 0 |
| --- | --- | --- | ---: | ---: |
| 00000 | `0xf161420d` | 7 | 200 | 303 |
| 00100 | `0xf161520d` | 00104507 | 424 | 512 |

On the second input the actual tag trace uses the variable phase-5
appendant at commands 109 and 309. The charge sum is seven.
The final three sampled heads are at 394, 404 and 414.
[Raw replay](../../../Rule30/FlareTrackCoincideStrideTrial.lean) and the
physical gate agree at every request through the first trigger.
Increasing m adds 286m ticks to the alarm date.

[The same two rows](../../../Rule30/FlareTrackCoincideStrideFamily.lean)
work at every width 5·2^r. Place the five letters every 2^r positions
starting at zero. Fill every intervening position arbitrarily.
The first r sweeps discard these fillers. The initial test and the
first empty date move by forty commands per extra letter.
[The entire scheduled bit stream is unchanged](../../../Rule30/DoubleRelayBobbinTrackStrideFold.lean).

These patches were found by finite trace matching. They reproduce
the requested bits on one orbit. The extended family has just two
distinct gate trajectories, both halting. There is no proof of a wire
from the moving reader, an unbounded range of physical trigger dates
at fixed m, or delivery on an arbitrary compiled instance.

```sh
lake build Rule30.FlareTrackCoincideStrideFamily
make orbit_fast
python3 -m research double_relay_bobbin_track_stride 00001 00100 --trial
python3 -m research double_relay_bobbin_track_stride 00100 00100
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_stride.py
```
