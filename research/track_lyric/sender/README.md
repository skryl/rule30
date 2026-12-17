# A one-register schedule and its first armed slot

[Lyric](../overview/README.md) uses an assisted command calendar. The schedule
below needs one unbounded integer between commands, reads one moving cell
and requests one slot per command. The physical west can apply its phase
test on the same unedited row. **Generating the requested traffic remains
open.** The first enabled slot already gives a false alarm on an
editable latch. A separate one-bit receiver also fires on the shared
initial cone of every compiled CM2 instance, including a looping one.

For a direct positive report with no external appointments, see
[the gap experiment](../gap/README.md). A fixed pair of local
pulses recurs after a grant. There is a proved false-alarm family for
listening to only one early pickup pair. See [predetermined
paths](../path/README.md) for a separate limitation on the standard
eight-rule Queue encoding.

For a verified partial solution on a specific editable program, see
[the 010 Latch installation](../interval/README.md). It consumes
every original binary command, tracks a property of the actual
generated queue and gives recurrent stationary reports. The full
terminal equivalence there uses a restricted family of inputs.

## Exact interface

Take the [filtered Strike Grid](../../../Rule30/PentaTollEastStrikeGridFiltered.lean)
with slot length `B = 524288`. Slot `i` has two raw pickups, with the early
one listed first.

| Time | Site | Required value for an alarm |
| --- | ---: | ---: |
| Bi + 69108 | 168 | 1 |
| Bi + 69116 | 165 | 0 |

The west accepts just this pair on slots `i % 14 = 5`. A hit is observed
as two identical 4096-bit vertical words at site −881 starting at
`Bi + 70515` and `Bi + 183726`. The fixed detector tests the two windows
at every possible start. The equivalence includes startup and all
intervening ticks.

The [literal eastern layout](../../../Rule30/TrackLyricInput.lean) beginning at
site 8 is

```
0000  (0b for each tape bit b)  1  y  0001  000...
```

Here `u` is the literal cyclic-tag tape, and `y` is any finite working
word, possibly empty. The first high on an even site from 12 delimits
the tape. The moving clock starts at `b = 13 + 2|u| + |y|`. At time
`t`, cell `b+t` reads `0011` cyclically, by the [four-cell
recurrence](../../../Rule30/TrackLyricEdge.lean), regardless of the western data.

For queue `w` at command `k`, let `C(w)` have octal digits 4 or 6 in
little-endian order for false or true. The external observer boots from
`C(u)+1` and maintains

```
A = 2^(3k) (C(w)+1)
j = v₂(A)
v = A / 2^j
t = 4 B A − 3 v
i = 14 A + 5 − 7 floor(v / 2^32) + 14 |y|
```

The single moving read at time `t` returns the head. Indeed `t % 4 = v % 4`
and the two possible residues are 1 and 3. For an ongoing source,
`j = 3k` and the bit length of `A` gives the write extent. Add the usual
Queue skip for that head and `2^bitLength(A) C(appendant)` to obtain the
next age. The [cursor proof](../../../Rule30/TrackLyricSender.lean) establishes
this for all commands. The integer encodes the whole queue, and the
choice of read date already encodes the head. This remains substantial
external work.

[The timing proof](../../../Rule30/TrackLyricPace.lean) gives strictly increasing
sample and request dates. Both pickups are in the forward light cone of
the corresponding moving read. At a requested slot the western phase
test succeeds precisely when `|w| ≤ 10`. Bit 32 of `C(w)+1` is the high
bit of digit eleven, so the other phase is always 12. The phase survives
any nonnegative delay of a multiple of fourteen slots.

### What still has to be generated

[Sender.Traffic](../../../Rule30/TrackLyricGrid.lean) takes a retention sequence
and a delay per command. The delivered slot is `i + 14 delay(k)`.

* Every actual `10` at phase 5 must coincide with a retained delivery.
  This includes the very first such slot.
* Every retained delivery at phase 5 must produce `10`. This asks only
  for short queues. Single highs and other phases are unrestricted.

For an ongoing source, `reports` then classifies every possible detector
start. For a latch emitter, `safe` gives soundness even under omissions.
Keeping some command in every tail of every residue class modulo 40
gives completeness from every listening date. Every 41st command
suffices. The theorem `cm2` specializes this to the actual fixed
eight-rule interpreter and the partial CM2 semantics. Its traffic
hypothesis remains unproved. A reduction would require an effective
choice of the finite work word for every input.

## Two alternatives with a physical register

Both alternatives use [Grid memory](../../../Rule30/PentaTollEastStrikeGridMemory.lean)
with one raw pickup at `(Bi + 69193, 220)`. A grant means this pickup is
high at phase 5. The moving read is inside its backward light cone. The
stationary detector is unchanged. Each alternative has its own fixed
periodic western stock, so its pickups must be checked on its own row.

* [Release](../../../Rule30/TrackLyricRelease.lean) uses Grid's
  [permanent latch](../../../Rule30/PentaTollEastStrikeGridLatch.lean). Before
  any earlier grant, a grant must occur exactly when a retained
  eligible command is due. Only one such successful transmission is
  needed. From that slot onward the detector fires once per slot
  regardless of all future pickups. On negative inputs this law rules
  out every grant. The theorem `Release.cm2` is conditional on this
  startup and first-delivery law, named `Once`.
* [Confirm](../../../Rule30/TrackLyricConfirm.lean) tolerates one unrelated
  armed high anywhere, including startup. It stores the first grant
  and reports only on subsequent grants. Each retained eligible
  command must be delivered. Every grant except at most one must
  match a retained eligible command. Under this `OneError` law and
  the same retention fairness, `Confirm.cm2` gives soundness and
  completeness from every listening date.

[MemoryHorizon](../../../Rule30/TrackLyricMemoryHorizon.lean) relates either
register's common-prefix trial to every compiled instance. Both
unguarded laws fail that test.

### A looping CM2 that sets the permanent latch

Use CM2 example 3 with table `[decX 4, incX, decX 0]`. From zero
counters the sequence of `(pc, x, y)` is

```
(0,0,0) → (1,0,0) → (2,1,0) → (0,0,0)
```

With Release's western stock, the initial packet is `01110010`.
A reference tape of 176,000 zero letters covers both detector windows.
The first six readings at site 220 are `100101`. Only slot 5 is enabled.
Its pickup at tick 2,690,633 is high. At tick 2,690,996 the admission pin
at −8 is high. The site −881 words occur at the following dates.

| Slot 5 offset | First tick | Last tick |
| ---: | ---: | ---: |
| 70515 | 2691955 | 2696050 |
| 183726 | 2805166 | 2809261 |

The one bit in `MemoryHorizon.Observed` is external finite simulation
evidence. Given that bit, Lean's `stuck` proves a match in *every* slot
from 5 onward for every CM2 input with any finite auxiliary word.
`falseAlarm` specializes to this nonterminating machine, and `veto`
excludes `Once` for every retention sequence and every delay.
[The standalone replay](track_lyric_negative.py) verifies both full
windows as well as the bit and the source loop.

### A second grant on the same loop

The Confirm replay uses a different western program. The site-220
readings are high in all 20 tested slots. Slots 5 and 19 are the
only enabled ones. The first pickup at 2,690,633 sets the register.
The second at 10,030,665 produces a high pin at 10,031,028 and both
full detector windows starting at 10,031,987 and 10,145,198.
Given these two finite observations, `MemoryHorizon.Twin`,
the theorem `secondAlarm` proves a false alarm on example 3 and
`exhausted` refutes every choice of the single tolerated error
for every compiled input. This establishes one false report.
Subsequent reports depend on subsequent grants.

Moving the pickup to site 168 gave the sequence
`00110011000000010000` on the separate EastLatch run.
Neither enabled slot triggered. On the Paired installation the
two enabled pickup pairs were both `01` and all 20 slots were quiet.
On the complementary Heartbeat installation both enabled pairs
were again `01`, with 20 pulses and no interruption. These later
experiments check a finite horizon for each independent row.

### A physical guard for the shared header

[Guard](../../../Rule30/TrackLyricGuard.lean) uses the same one-bit register
and keeps the admission pin muted as it writes an explicit startup
marker. For a chosen slot `n`, write 1 there and 0 in all other slots
through `n+1`. The register at site 5 sampled at `Bi + 69537` remains
low up to and including slot `n`, then reads high in slot `n+1`.
This marker occurs regardless of the raw pickups. No alarm can be
started by any of those slots. Starting in slot `n+2`, use Release.

[Arm](../../../Rule30/TrackLyricArm.lean) takes `n = floor((12+2|banner|)/B)`,
where `banner` includes the fixed interpreter bank. This is at least
68,719,479,808 slots. The resulting west is eventually periodic with
one fixed finite prefix for all CM2 inputs. It suppresses every slot
whose pickup cone reaches only the proven common header. Every
scheduled delivery comes after that guard. `Guard.cm2` needs agreement
only from reopening through the first grant. This guard follows a
fixed timetable. It provides no evidence yet of correct delivery or
absence of false grants in the later interval. The small replay with
`--marker 4` demonstrates the command sequence on a much shorter scale.

## Tests that exclude simple generators

* **Using only the moving edge.** Any test of an entire fixed-width
  right-moving strip fails on the editable latch table `010`, even
  with the literal length, arbitrary computation, and infinite time.
  [Lift](../../../Rule30/TrackLyricLift.lean) interleaves `d−1` zeros after each
  letter of `00000` and `00100`, where `d = 2^h`. Both literal tapes
  have `40d` bits. After `200(d−1)` commands they return to their
  respective five-letter tapes. One has length 8 at `200d + 40i`,
  while the other stays at least 12 bits long. Yet for any fixed
  work word `y`, the two orbits agree everywhere from
  `b+t−(32d+|y|+1)` eastward at every tick. [Strip](../../../Rule30/TrackLyricStrip.lean)
  proves the separation by locality. The external seed in the
  one-register schedule supplies information missing from this strip.
* **Unshifted Lyric.** A periodic mask alone cannot uniformly identify
  the short optional pulses of the generic ongoing protocol.
  [Collision](../../../Rule30/TrackLyricCollision.lean) finds suffixes preserving
  the launch residue for any given period. [Unshifted](../../../Rule30/TrackLyricUnshifted.lean)
  realizes the collision arbitrarily late, at equal calendar rank and
  equal program phase, on two inputs to the same eight-rule all-copy
  program. This example concerns generic ongoing programs. For the
  original calendar, the positive delay `7B floor(v / 2^32)` fits
  [Lyric's jitter allowance](../../../Rule30/TrackLyricSlew.lean). It separates
  the two lengths, and none of the three background dates can pass
  the physical phase test.
* **Periodic raw pairs.** For the new schedule even the delayed slot of
  command `k` is at least `2^(3k)`. On every arithmetic progression
  `s + pi` with positive step, at least one of the first
  `floor(log₂(s+p))+2` slots fails admission under Traffic.
  [Spacing](../../../Rule30/TrackLyricSpacing.lean) and
  [Obstruction](../../../Rule30/TrackLyricObstruction.lean) therefore exclude
  eventually periodic pickup pairs on a reporting instance. This uses
  the specified one-delivery-per-command relation.
* **Work bits placed after the tape.** Every Fixed interpreter word
  begins with 672,987 zero letters. The [common cone](../../../Rule30/TrackLyricHorizon.lean)
  covers both raw pickups in slots 0 through 20, including slots 5 and 19,
  whatever the CM2 table, state or work word. Including the fixed bank
  gives at least 2,251,799,914,348,544 common letters. The [waiting
  bound](../../../Rule30/TrackLyricWait.lean) shows that any sound detector of
  this form must stay silent for all starts below
  36,028,798,629,576,716. This follows by comparison with the looping
  instance of CM2 example 3 and needs no traffic hypothesis.

## First-slot replay

Use the editable table with latch payload `010`. Expand each five-bit
word by `0 → 10000000`, `1 → 01000000`, use that tape literally and
take the work word empty. The [cycle proof](../../../Rule30/TrackLyricCycle.lean)
checks all sixteen words whose middle bit is high. Both phase and tape
agree at commands 208 and 392, and the queue always has at least
23 bits. These are negative examples for the short-queue test.

| Word | Minimum length | Slot 5 raw pair | Digit | Two-window alarm |
| --- | ---: | --- | ---: | --- |
| 11110 | 23 | 01 | 0 | no |
| 00101 | 24 | 11 | 1 | no |
| 00100 | 24 | 00 | 2 | no |
| 11111 | 23 | 10 | 3 | **yes** |

The raw pairs are exact finite computer replays, external to Lean.
The last row alone refutes Traffic for that literal input, regardless
of omissions or delays. [Witness.fails](../../../Rule30/TrackLyricWitness.lean)
assumes those four pair values. Using [Grid causality](../../../Rule30/PentaTollEastStrikeGridCausality.lean),
it proves that every nonzero repeated truth table there admits some
negative. The zero mask silences the receiver altogether. This scope
keeps the earlier west unchanged, uses the same two pickups and repeats
the chosen table at phase 5. The four words are editable latch fixtures.
They do not establish a false alarm on a compiled CM2 instance.

The real CM2 prefix can be checked without constructing the entire
interpreter. The first 170,000 zero letters give the same slot 5
pickups, observed as `00` in a direct cone. In a split cone, each west
return supplies the exact first `B` bits of the current slot. The
eastern bits affecting any remaining sample are carried from the
previous slot. The [slot-boundary theorem](../../../Rule30/PentaTollEastStrikeGridStock.lean)
makes this an exact decomposition of one unedited orbit. The split
cone through tick 10,149,293 agrees with the direct slot 5 replay.
For the two-pickup policy, the observed pairs in slots 0 through 19 were

```
00 01 00 01 11 00 00 00 11 11 00 11 11 00 00 11 11 11 11 00
```

Both armed slots were quiet and every primary admission pin was low.
This is a finite check. It leaves the later behavior open.

| Slot | Pickup times | Pin time | Window starts | Last checked tick |
| ---: | --- | ---: | --- | ---: |
| 5 | 2690548, 2690556 | 2690996 | 2691955, 2805166 | 2809261 |
| 19 | 10030580, 10030588 | 10031028 | 10031987, 10145198 | 10149293 |

## Reproduce

```sh
python -m unittest tests.python.track_lyric.test_track_lyric_sender
python -m research track_lyric_sender --word 00000 --count 500
make orbit_fast preload_fast
python -m research track_lyric_sender --witnesses
python -m research track_lyric_sender --direct-prefix
python -m research track_lyric_sender --fixed-prefix 19
python -m research track_lyric_negative
python -m research track_lyric_sender --fixed-prefix 19 --memory confirm
python -m research track_lyric_sender --fixed-prefix 19 --memory east
python -m research track_lyric_sender --fixed-prefix 19 --memory paired
python -m research track_lyric_sender --fixed-prefix 19 --memory heartbeat
python -m research track_lyric_sender --fixed-prefix 5 --memory guard --marker 4
```

The commands after the build evaluate millions of ticks. The first two
commands exercise the observer and short source checks quickly. The
large replays use the same raw Rule 30 backend as the other Grid tests.
