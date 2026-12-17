# Eight cyclic tag rules suffice for two counters

For **every finite two-counter program**, the compiler produces eight
binary appendants. Start the cyclic tag machine in phase zero. For
**every** starting label and pair of natural numbers, its compiled
queue empties exactly when the two-counter program halts. The same
appendants run all those inputs, with no bound on the computation.
Only one of the eight appendants depends on the program. Compiling
a [fixed interpreter](../../double_relay/bobbin_universal/README.md) once also
removes that dependence.

The Lean endpoints are [Binary.eight, Binary.correct and Binary.moving](../../../Rule30/DoubleRelayBobbinTrackTwo.lean)
in `Rule30.DoubleRelay.Bobbin.Track`. The first two concern ordinary
cyclic tags, one command per bit. The third uses the
[Rule 30 queue](../../../Rule30/CompassQueueEncoding.lean) on one finite patch
between blank tails. It requires an **external moving observer**.
A stationary detector for this family is still open.

## One table for every program

[Fixed.correct](../../../Rule30/DoubleRelayBobbinTrackFixed.lean) uses a
single closed term `Fixed.source` for every program and input.
`Fixed.input p s` encodes an arbitrary finite program p and configuration
s. The compiled interpreter has 719 labels. Its entry is always 3 and
its second register starts at zero. The first register stores the
program and configuration together as a natural number N. In particular,
the tape constructor never needs to know whether execution halts.

There are two proved ways to run that interpreter. The cost bounds
below count the eight appendants together. They are upper bounds.

| Compiler | Controller letters per label | Initial controller cells | Total appendant bits at most |
| --- | ---: | ---: | ---: |
| [Fixed](../../../Rule30/DoubleRelayBobbinTrackFixed.lean) | 312 | 2 max(1,N) or fewer | 55,653,601,027,071,032 |
| [Twin.Fixed](../../../Rule30/DoubleRelayBobbinTrackTwinSource.lean) | 9 | 2(2^N + 1) + 1 | 32,985,373,999,160 |

The smaller table uses two identical banks. Each counter x is
represented by 2^x tokens in each bank. Increment doubles them.
For a decrement, a running XOR identifies alternate tokens to retain.
The parity at the separator detects the zero case because the only odd
power of two is one. A second pass broadcasts the branch and restores
the second bank's missing token on zero. This uses one or two controller
passes per live instruction.

Both versions are mathematical constructions with substantial space
costs. A [compressed replay](../symbolic/README.md)
can query individual bits and verify trajectories without allocating
the full literal queue. `Fixed.moving` gives the same moving observer
and fixed blank exteriors across inputs. Replacing that observer with
one fixed finite detector is a separate requirement.

## What the eight rules do

Let X₀ = 10000000, X₁ = 01000000, Y₀ = 00100000, Y₁ = 00010000
and Z = 0000. Apply X and Y letter by letter to binary words. For one
finite word P the [literal table](../../../Rule30/DoubleRelayBobbinTrackShape.lean)
is

| Phase | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Append on 1 | Y₀ Z | Y₁ Z | X₀ | X₁ | Y₀ Z | Y(P) Z | empty | empty |

A zero skips the append. **Every** command deletes the head and
advances one phase modulo eight. The total table length is 8|P| + 56.
The starting tape is X(w). For example, with P = 1011, the phase-5
appendant is Y₁ Y₀ Y₁ Y₁ Z. This small P illustrates the instruction
format. Compiling a counter table requires a much longer P.

In two queue generations [Weave](../../double_relay/bobbin_weave/README.md) maps
a phase half p and a word w to another such pair. Old positions
start at zero.

* From p = 0, retain the even positions of w.
* From p = 1, retain the odd positions, replacing 0 by 0 and 1 by P.
* In either case toggle p exactly when the old length is odd.

Thus **the queue selects the stride**. If M = 2^(h+2) and
|w| = M t + M/4, then h+1 even-position sweeps leave an odd word
of length 2t+1. The next sweep extracts positions M j + M/2 from
the original word and expands the selected bits. It returns to p = 0.
[Track.progression](../../../Rule30/DoubleRelayBobbinTrack.lean) proves this
schedule. The residue-class construction draws on the track idea in
[Halava, Lemma 2](https://arxiv.org/abs/2611.29559v2). The selector,
its variable stride and the reductions below are proved here directly.

## A finite controller on an expanding tape

The [array simulation](../../double_relay/bobbin_weave_counter/README.md) stores
a counter as a mark at the bit reversal of its value. Interleaving
one new position after each old one doubles the capacity and preserves
both values. A finite comparison of successive digits finds the new
mark for an increment or decrement. Testing the first position detects
zero. The [compressed alphabet](../../../Rule30/DoubleRelayBobbinWeaveCounterSmallRun.lean)
uses 312 letters per instruction label.

Each [controller pass](../../../Rule30/DoubleRelayBobbinTrackTypes.lean)
has one common mode. A live letter emits a nonempty finite word.
A local pass needs no signal. A prefix pass supplies the inclusive
running XOR of an even number of flags. A broadcast pass has at most
one flag and supplies its presence to every letter. A halt pass empties
the array. The counter proof checks these requirements on every
reachable nonempty word, including intermediate passes.

## How P implements the controller

For an alphabet of size n set B = 2^(floor(log₂(3n+2))+2).
A [symbol](../../../Rule30/DoubleRelayBobbinTrackSymbols.lean) has a distinct
address a below B/2 and a width L. Its binary frame is

    0^a  P  0^(L−a)

Here |P| is a multiple of 16B. Ordinary frames have L = 16B. A
prefix flag adds 4B, a broadcast flag adds 2B, and the first real
letter on halt adds B/2. A unique end marker has L = 18B.
The selected offsets are relative to the beginning of each frame.

| Pass | Stride M | Entering offset | Effect of a flagged real letter |
| --- | --- | --- | --- |
| Local or absent broadcast | 8B | 4B | No change |
| Prefix XOR | 8B | 4B or 0 | Switch between the two offsets |
| Present broadcast | 16B | 8B then 6B | Switch once to 6B |
| Halt | 2B | B then B/2 | Switch once at the first real letter |

Leading shadows see the same entering offset as their real letter.
They do not change it. The current letter knows its flag, so a prefix
letter can use the inclusive XOR even though its address uses the
incoming parity. At the end the marker brings the offset to M/4 in
all four cases. [Trace](../../../Rule30/DoubleRelayBobbinTrackTrace.lean)
and [Entry](../../../Rule30/DoubleRelayBobbinTrackEntry.lean) turn this into
the required length congruence. No external command sets M.

Within P a frame requests residue (offset − a) mod M. The
[address proof](../../../Rule30/DoubleRelayBobbinTrackAddress.lean) rules
out every cross-letter collision. The only possible same-letter
overlap between distinct lanes is offset 0 at stride 8B and offset
8B at stride 16B. The two are requested together only on a bare
copy of P, whose live tracks are entirely ones. [Interpolation](../../../Rule30/DoubleRelayBobbinTrackTable.lean)
therefore constructs one consistent binary word. Unused positions
default to zero.

### Why padding survives another pass

A short frame stands for a full frame with a single 1 in place of P.
Every real letter emits a shadow of the first output letter followed
by the output itself. A shadow emits two shadows of the updated first
letter. The end marker emits a guard and a marker. A guard emits two
guards. All ordinary fragments now begin and end with enough zeros
to [trim](../../../Rule30/DoubleRelayBobbinTrackTrim.lean) exactly the slots
already supplied by the input frame's margins. Fill unused positions
**between** the two parts with ones. After substitution those become
bare copies of P. They preserve alignment, and each such copy produces
only more copies on a live pass.

The length of P is 16B times the maximum untrimmed short output
length over the finite requests. [Cost](../../../Rule30/DoubleRelayBobbinTrackCost.lean)
bounds it by a polynomial in alphabet size and maximum output length.
The constants are large, and the queue can grow very quickly.

[Packed](../../../Rule30/DoubleRelayBobbinTrackPacked.lean) proves that the
shadows stay associated with the correct next letter on every live
pass. On a halt pass both selected tracks are all zero, including
those of every bare P. The [remaining zeros drain](../../../Rule30/DoubleRelayBobbinTrackZero.lean).
The [halting bridge](../../../Rule30/DoubleRelayBobbinTrackSim.lean) proves the
converse by descent on an actual finite halting time, ruling out
premature exhaustion inside a pass.

## Check the result

```sh
lake build Rule30.DoubleRelayBobbinTrackFixed Rule30.DoubleRelayBobbinTrackTwinSource
python -m unittest tests.python.double_relay.test_double_relay_bobbin_weave tests.python.double_relay.test_double_relay_bobbin_weave_counter
```

The two Python suites check the literal cyclic-tag sweeps and the
array controller separately. The [compiler proof](../../../Rule30/DoubleRelayBobbinTrackCompiler.lean)
connects them for every safe input and every duration.
