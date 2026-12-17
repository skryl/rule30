# A quiet execution contains the complete moving terminal signal

The forty-command terminal cycle cannot replace authentication by itself.
On **one fixed four-instruction counter machine** the quiet Rule 30
trajectory contains a translated copy of the positive trajectory. The
copy includes initialization, the computation leading up to the first
terminal report, and every subsequent report. This is an exact equality
of full moving rows, including all ticks between reads.

[Mirror.aliases](../../../Rule30/DoubleRelayBobbinTrackMirror.lean) proves that
each nine-cell terminal test succeeds again on the quiet input. Every
such copied date fails to be an opening **at any command number**.
The authenticated [sensor](../../../Rule30/DoubleRelayBobbinTrackContactSensor.lean)
stays silent on that input.

## The two inputs

Use the same [fixed eight-phase interpreter](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean)
throughout. Its source and zero exteriors stay fixed, as does the
following counter program, starting at label 0.

| Label | Instruction |
| --- | --- |
| 0 | Decrement X and go to 1. On zero go to 2. |
| 1 | Decrement Y and go to 0. On zero go to 3. |
| 2 | Halt. |
| 3 | Increment Y and stay at 3. |

This halts exactly when X ≤ Y. Both cyclic-tag runs continue forever.
Only the halting counter run reaches the authenticated terminal cycle.

Choose any prefix length K and any positive period M.
[Mirror.shadow](../../../Rule30/DoubleRelayBobbinTrackMirrorShadow.lean)
supplies K ≤ a < b ≤ K+M and a positive delay D divisible by M.
The positive input is (X,Y)=(a,b), the quiet input is (b,a).
Their initial cyclic-tag tapes have equal length and agree on the
first K bits. At every tick, the entire history on rays ≥ −K also
agrees. On every ray r and tick t,

```
quiet(D+t, D+t+r) = positive(t, t+r).
```

The coordinates in this equality are ordinary tick and physical site.
The delay D is common to all reads, so it preserves gaps and absolute
clock phases modulo M.

[Mirror.disjoint](../../../Rule30/DoubleRelayBobbinTrackMirrorDisjoint.lean)
gives a stronger separation. No authenticated opening row on either
branch is identical to an authenticated opening row of the other,
even before the counter test reaches zero. Two such identical rows
would determine the same command number and full queue state. Their
future terminal behavior would then agree.

## Why swapping the counters works

Each bank begins with 2^X records for X and 2^Y records for Y. Set
aside one fixed first X and one fixed last Y. The remaining records
are U repeated 2^X−1 times, then V repeated 2^Y−1 times.
[The actual compiler](../../../Rule30/DoubleRelayBobbinTrackMirrorPacket.lean)
uses two equal-length records. V shifts the common payload three
positions deeper than U in its zero-padded frame. The base-eight Queue
body therefore weakly increases, by the adjacent transposition proof
in [Shift](../../../Rule30/DoubleRelayBobbinTrackMirrorShift.lean).

Write B for Queue body. Substituting U for the first n copies of V
reduces the body by

```
loss(n) = B(V^n) − B(U^n).
```

The remaining suffix cancels at every fixed total length.
Among K through K+M, two exponents a<b give the same residue
of loss(2^a−1) and loss(2^b−1) modulo M. Consequently swapping the
counts preserves the complete body modulo M, even after including
both banks and all fixed script and control records. The positive
input has the larger body. Equality would give the same board and
contradict the authenticated sensor.

The [shared Queue identity](../../../Rule30/DoubleRelayBobbinTrackShared.lean)
now gives D equal to the panel spacing times the difference of the
two bodies. This places the positive input exactly inside the quiet
moving trajectory.

## Which detectors this rules out

[Mirror.no_periodic and Mirror.no_recurring](../../../Rule30/DoubleRelayBobbinTrackMirror.lean)
exclude tests applied at every possible origin with a periodic clock.
The test can use the initial tape length, first K bits, entire history
on rays ≥ −K, and an arbitrary predicate of all moving rows from that
origin. It can examine an arbitrarily long segment before reporting.
Requiring arbitrarily late reports makes no difference. This specializes
[Queue's diagonal obstruction](../../compass_queue/diagonal/README.md) to two real
inputs of one fixed compiled counter program with persistent signaling.

A detector tied to a fixed physical column, a nonperiodic absolute
origin, or stored history extending below every fixed ray is outside
this result. The proof leaves open whether a physical device can
distinguish genuine openings without the moving reader.

## Reproduce

```sh
lake build Rule30.DoubleRelayBobbinTrackMirror
python3 -m research double_relay_bobbin_track_mirror --prefix 4 --modulus 35
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_mirror.py
```

For K=4 and M=35 the replay finds (4,16) and (16,4). Each initial
cyclic-tag tape contains 13,521,072,647,634,944 bits. Their common
prefix has at least 1,649,300,996,096 bits. The payload coefficients
are both 24 modulo 35.

The replay checks the congruence directly on the packed input words.
It treats the shared payload body as an indeterminate and sums
(8^8)^i over each payload start i. Equal lengths and equal coefficients
suffice for the actual payload. The tests compare this arithmetic
against literal Queue bodies for small words. The enormous Rule 30
diagrams and their infinite copied reports are established in Lean.
