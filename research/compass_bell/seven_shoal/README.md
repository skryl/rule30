# Shoal

A fixed binary cyclic tag system and a stationary Rule 30 alarm agree
on the [command machine](../../watch/program/README.md). Every tick has an exact
binary frame. Every binary mark has a corresponding physical hit.
The alarm watches `01` continuously. No time labels or commands are
injected into Rule 30 after installation.

The western exterior has spatial period 155. It can keep issuing
commands after the finite prefix expires. This avoids the permanent
pinning argument for [Shore](../seven_shore/README.md). The
[main theorem](../../../Rule30/CompassBellApertureSevenShoal.lean) compiles
arbitrary finite command lists of even total duration and arbitrary
finite binary data. **Undecidability of this command machine is open
here.** An arbitrary cyclic tag program can run farther east on the
same orbit. Its moving decoder still needs a separate qualification
argument to connect its marks to the stationary alarm in general.

## The source and the binary scanner

A state consists of a finite list of natural numbers and an eastern
word `x`, low bit first. A low bit of one finishes the computation.
Otherwise the current command `p` applies one tick with boundary zero
and `p` ticks with boundary one. Each tick on the word is

```python
((x << 1) | boundary) ^ (x | (x >> 1))
```

After the finite list, commands 5 and 3 alternate forever. The
command-machine proof in [WatchMachine](../../../Rule30/WatchMachine.lean)
gives the unedited Rule 30 trajectory until detection. Its monitor
uses sites 0 and 1. Shoal translates the row by one, so its alarm
uses sites 1 and 2.

The initial binary tape has the [Well](../seven_well/README.md)
clock, a separator, a window of data and an end token. For total
prefix duration `D`, set `d = 31*(D/2)`. The window starts at
`-d` and has `m = d + 6 + log2(x)` cells, taking `log2(0) = 0`.
Use any clock `k` with `m ≤ 2^k`. The initial decoder `code 0`
counts the tags through site 2 and copies the bits literally.
The binary table has 260000 phases, independent of list, word and
clock.

During the scan, the two leftmost data labels follow the advancing
western rim with period 310. Every other data label stays at 28.
The time labels on individual tokens survive the complete sequence
of lag passes. Each epoch expands the window by one site per side
and increases `k` by one. The raw decoder `snapshot` uses the first
data label to restore the outer phase. The western period and a
blank eastern exterior complete the entire row at each boundary.

A neighborhood `000` sends an unmarked one head at phase zero.
Both `010` and `011` send a marked one head at phase one. In all
three cases the appendant writes the new tagged bit at site 2.
The other neighborhoods update the cell directly.

* [Path](../../../Rule30/CompassBellApertureSevenShoalPath.lean) gives
  frame indices `h(t)` and increasing indices `r(t)` inside
  those frames. At `h(t)` the whole row is readable. At each request,
  `r(t)` follows consumption of the entire frame's original tape and
  is at least `2^t` binary steps into the frame. Marks occur exactly
  at `r(t)` for physical hits, even after earlier hits.
* [Sweep](../../../Rule30/CompassBellApertureSevenShoalSweep.lean) forces a
  request within the first 27 ticks of the autonomous 5,3 loop on
  every eastern word. Input 2110 first requests at tick 26.
  [Cycle](../../../Rule30/CompassBellApertureSevenShoalCycle.lean) applies this
  at successive returns. On every silent run, every aligned 30-tick
  window after prefix exhaustion has a fresh negative probe.
  Word 164 with no prefix is one such run.
* [Drain](../../general/drain/README.md) separately turns marked acceptance of the
  binary scanner into empty-tape halting. The predicate `empty`
  takes the original binary input to the compiler.

## Independent counts and a changing register

[Quarter](../../watch/quarter/README.md) supplies a moving two-bit register and a
NAND continuation. On the raw binary tape the left part depends only
on the clock, count `n`, opcode and continuation. The right part
depends only on count `m`, two literal bits `a,b` and an arbitrary
upper payload. Hold the clock fixed and large enough for all pairs
in any finite comparison.

Every matched twelve-cell block supplies a fresh negative probe at
its start. There are at least `min(n,m)+4` such probes.

* For `m < n` the first hit is at `30*m + 120`.
* For `n < m` the first hit is at `30*n + 121`.
* For equality the register starts with low digit `!a` and high
  digit `a == b`. After `m` increments modulo four, any binary Boolean
  operation on the two digits supplies the continuation. A first
  positive test at index `i` gives a hit at `30*m + 185 + 100*i`.
  If there is no positive test, the alarm stays silent forever.

[Cross](../../../Rule30/CompassBellApertureSevenShoalCross.lean) gives the first
binary mark at the corresponding `r(t)`. With counts multiplied by
four, both operands zero, XOR and any even number of negations,
the result is exactly inequality. Shared right suffixes distinguish
arbitrarily many left prefixes, even under any lower bound on both
counts. [Separate](../../../Rule30/CompassBellApertureSevenShoalSeparate.lean)
proves nonregularity of the literal binary marked language, physical
detector language under `code 0`, and input predicate for Drain.

## A command sent after installation

[Mounted.every](../../../Rule30/CompassBellApertureSevenShoalMount.lean)
recovers actual moving Queue configurations for every nonempty
step of an arbitrary binary cyclic tag computation on a Sentry
mount. This is a moving observation.

For the two one-symbol inputs of the [Sentry copy program](../../watch_head/sentry/README.md),
[Contact.coupled](../../../Rule30/CompassBellApertureSevenShoalSentry.lean)
also proves the stationary correspondence, including for the source
started after its first command. Both inputs have **empty command
prefix**. The binary frames show the emitted bit at site 3180 at
tick 3136, then its complement at the stationary pin 29 at tick
17233, in unshifted coordinates. The positive history first reports
at 25310. The other history stays silent forever. Both histories
contain at least 843 disjoint early windows with freshly generated
negative one heads.

[Contact.substitution](../../../Rule30/CompassBellApertureSevenShoalTransmit.lean)
tests causality separately. At the positive history's actual
post-write frame, the initial binary tape is gone and more than
`2^3090` steps have elapsed. Replacing one data token for zero
with the token for one changes exactly the corresponding physical
site. The pin becomes zero and the stationary verdict reverses.
Restart on the original binary frame reaches a mark. Restart on
the changed binary frame stays unmarked forever.

## Replay

```sh
python -m research compass_bell_aperture_seven_shoal --counts 4 3
python -m research compass_bell_aperture_seven_shoal --counts 4 4 --ops '1?' --ticks 410
python -m research compass_bell_aperture_seven_shoal --word 0x230179fe4aabf1de4 --ticks 25311
python -m unittest discover -s tests -p test_compass_bell_aperture_seven_shoal.py
```

These runs first hit at ticks 210, 405 and 25310. The tests compare
all scanned windows with an independent packed Rule 30 cone.
On short clocks they also check literal binary passes, skipping
only zero runs. The optional `--timed` integer cost is for replay.
The proofs use exact existential binary indices and inequalities.
