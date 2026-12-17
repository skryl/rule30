# A one-register reader for both fixed universal eight-rule Queues

[Slots.fixed and Slots.twin](../../../Rule30/TrackLyricWestCM2.lean) prove a
termination equivalence for **every finite two-counter table and
initial state**. Each compiler uses one fixed eight-rule cyclic
program, one unedited Rule 30 orbit with blank tails, one path
determined by elapsed time alone, and one natural-number register
initialized to a constant. The reader follows the actual commands
in order after a single scan of the original input. It never
enumerates proposed computations or proposed words.

On a halting input the reader reports exactly once. At that tick the
cell under the path is high. A looping input never produces a report.
The distinction between a high cell and a report matters. The reader
uses a **stateful gate** to decide which readings count. The bare
highs of this path do not characterize halting.

The externally supplied quantities at runtime are the current tick
and the single bit at its prescribed position. The program constants
are independent of the counter machine and its input. The only
mutable state retained between ticks is one integer. Its value is at
most linear in the bit length of elapsed time, so it takes
**O(log log(t+4)) bits** for either fixed compiler. A fixed local
recognizer without that memory remains open.

A [shorter calendar](../rapid/README.md) reaches the same decisions
with a cubic time bound in the actual strobe count. It stores the
pending strobe and two flags. Its exact schedule has a proved
state lower bound even for genuine Fixed inputs.

## The path

Write P for the fixed [Queue panel period](../../compass_queue/overview/README.md). All
divisions below round down, subtraction on natural numbers saturates
at zero and log means floor of the binary logarithm, with log 0 = 0.

```
E = log(t / P)
z = E / 8
h = z / (64 P)
q = h / 2^(log(h)/2 + 1) − 1
i = z mod (64 P · 2^(log(q+1) + 1))
x(t) = t − 3 − i
```

[Slots.pathOnly](../../../Rule30/TrackLyricWestCM2.lean) and
[Slots.origin](../../../Rule30/TrackLyricWestGeneral.lean) give this formula.
It uses a fixed number of word operations with bit length, shifts,
division and remainder. There is no table of calibrated taps. The
same position is used for every input, including ticks ignored by
the gate. The program enters the path only through P.

## What an elapsed date tells us

At an actual Queue launch let q count panel strobes since time zero,
k count commands, w denote the initial binary tape, and v the tape
then present. The absolute age of the moving row gives the identity

```
B([]) = 0
B(b :: v) = 4 + 2 b + 8 B(v)
q + B(w) + 1 = 8^k (B(v) + 1).
```

Each low octal digit of q before k is odd. For a consumed original
bit it is 1 or 3. After the original tape has been read it is 7.
Digit k is even. In particular, k can be recovered from q alone.
The [checked formula](../../../Rule30/TrackLyricWestDigits.lean) is

```
n = log(q)/3 + 1
a = 7 · (q AND floor(8^n / 7))
k = log(a XOR (a+1)) / 3.
```

After the first productive command, [Empty.address](../../../Rule30/TrackLyricWestEmpty.lean)
proves n = k + length(v). The number n is therefore the current
tail address. [Digits.suffix](../../../Rule30/TrackLyricWestHead.lean) also
shows exactly how the generated suffix appears in q. These identities
apply at genuine launches. They do not authorize arbitrary dates.

## Recovering decisions on one orbit

Use the [two photographs](../../../Rule30/TrackPairRead.lean) at strobe indices

```
A = q + 3 · 8^k
B = q + 7 · 8^k.
```

Compare columns from the moving ray −3 westwards. The first nonzero
pair in A/B order is 11 on a high head, 01 on a low head and 10 on
empty. To read them with one bit at a time, use
[these slots](../../../Rule30/TrackLyricWestSlots.lean) for column i.

```
width(q) = 64 P · 2^(log(q+1) + 1)
slot(q,i) = width(q) · (q+1) + i
E = 8 · slot(q,i) + d
t = P · (2^E + photo index)
```

The [bounds](../../../Rule30/TrackLyricWestRoom.lean) ensure there is room
for the first nonzero pair and that the photo index is smaller than
2^E. The path formula recovers the column from t. Adding 2^E strobes
preserves every chosen cell by periodicity of the right suffix,
as [Slots.visible](../../../Rule30/TrackLyricWestPhoto.lean) proves.

The register stores E. For each column read B first, with d=0 on the
survey or d=4 during execution. If B is zero, add 1 to E. If B is
one, add 2. Read A then. This remembers the first bit in the date of
the second. On 00 go to the next column. [Slots.meet](../../../Rule30/TrackLyricWestControl.lean)
proves this procedure reaches the first nonzero pair.

* **Survey.** Start at q=0, i=0, d=0. The register is 1024 P for
  every input. Remove one original head at a time, adding 8^k to q
  for a high and 3 · 8^k for a low. Ignore writes on this pass.
  At its first 10 pair, k equals the original input length N.
  All compiled inputs begin with a productive high. The first true
  return has q = 1 + 8^N B(rule 0), strictly after the survey.
  Here B(rule 0) = 39268272548. [Slots.primed](../../../Rule30/TrackLyricWestSurvey.lean)
  proves this startup using only physical readings.
* **Live execution.** Each 11 pair increases q by
  8^k + 8^n B(rule k mod 8). Each 01 pair increases q by 3 · 8^k.
  Start at column zero of the new q. The first 10 pair reports and
  locks the register. No list of past readings, word, step count,
  ordinal, restart signal or mutable program table is provided.
  [Slots.duration and Slots.fromFirst](../../../Rule30/TrackLyricWestRun.lean)
  prove each real step and the resulting termination equivalence.

The register is updated at each raw tick by
[Slots.update](../../../Rule30/TrackLyricWestTimer.lean). Comparing E with the
current epoch first permits short-circuit evaluation before forming a
distant date. [Slots.logBound](../../../Rule30/TrackLyricWestStorage.lean)
proves the memory bound on **arbitrary bit streams**. The elapsed
tick is an external clock and is excluded from the storage count.
The prescribed physical dates are extremely large. Small examples
can be checked exactly using periodicity.

## Same panel, opposite answers

[Example.yes and Example.no](../../../Rule30/TrackLyricWestExample.lean)
prove the answers for the rules `0,10` and period P = 16384. Input
`1` goes to `0` then empty. Input `11` goes to phase-one `10`,
then phase-zero `010`, and repeats these last two states forever.
Both use the same initial register and path.

| Input | Survey A/B | Live A/B replay | Raw readings checked | Theorem |
| --- | --- | --- | ---: | --- |
| `1` | 11, 10 | 01, 10 | 216 | One report |
| `11` | 11, 11, 10 | 11 | 208 | Silent forever |

The positive replay reports at t = 16384 · 2^31138513165 + 4079616,
at site t − 36. The numerical check on the loop stops after the
first live pair. The Lean theorem proves silence for all times.
For both rows the complete observed suffix, from ray −36 through
the blank east, returns after 8388608 ticks. The skipped duration
P · 2^E is divisible by that period for every individual reading.
The replay verifies the reduced observations a second time, evolving
the moving suffix from the header with reversed bit packing.
The exact numerical date comes from this replay.

```sh
python3 -m research track_lyric_west --rules 0,10 --word 1 --live 2 --limit 9000000 --suffix 48
python3 -m research track_lyric_west --rules 0,10 --word 11 --live 1 --limit 9000000 --suffix 48
python3 -m research track_lyric_west
python3 -m research track_lyric_west --rules 1
python3 -m research track_lyric_west --eight 010 001 --commands 120
python3 -m unittest discover -s tests -p 'test_track_lyric_west.py'
```

The two smaller one-rule commands cross-check against full raw light
cones. The `--eight` mode checks the date arithmetic on literal
eight-rule tape histories. It does not attempt to materialize an
eight-rule universal panel. [Slots.all](../../../Rule30/TrackLyricWestGeneral.lean)
covers every cyclic program with nonempty first appendant and every
input starting with a one.

## A faster reader and a caution about false highs

[Clock.fixed and Clock.twin](../../../Rule30/TrackLyricWestBoot.lean) use
two reads per real command after the first productive one. The timer
initially depends on the compiled tape length. At a launch time t a
western test one tick later recognizes an empty tape. At the first
clearance, u = t + P · 8^k, the time decoder gives k+1. This supplies
the correct site for a raw head test on the same predetermined
[multiplexed path](../../../Rule30/TrackLyricWestClock.lean). This version
still needs the panel's calibrated tap function. Its clock stores
the next physical date.

For the original western test alone, [Empty.fault](../../../Rule30/TrackLyricWestIntervals.lean)
places every false high on a looping input strictly inside a productive
write. [Empty.fixedPulse](../../../Rule30/TrackLyricWestVetoCM.lean) shows
that a Boolean signal at the start of each productive write after
startup suffices to suppress these errors. That signal is external
in this version.

The [non-erasing eight-rule Latch](../../../Rule30/TrackLyricWestCM.lean)
has a related one-cell read at genuine launch times. It gives late
reports on halt, but dropping authorization is unsound.
[West.falseAt and West.repeated](../../../Rule30/TrackLyricWestFault.lean)
exhibit arbitrarily late false highs on looping CM2 programs,
even with the entire putative terminal snapshot present. The
one-register tap-free theorem above concerns the empty-tape Fixed
and Twin compilers.

## What goes wrong without the starting date

[Shadow.returns](../../../Rule30/TrackLyricWestShadow.lean) gives a stronger
obstruction than isolated false highs. Fix any cyclic table, any
initial word w and any time cutoff. Choose n sufficiently large and
divisible by the number of rules. For **every** other word v the
unedited orbit of w then contains the complete moving Queue row of v,
with the head address advanced by n commands. The new launch strobe is

```
q₀ = 8^n (B(v) + 1) − (B(w) + 1).
```

It lies after the cutoff. Every actual command at time r on v now
has a counterpart at time P q₀ + 8^n r on w. Phase, production and
head are preserved. All the command gaps and the final clearance
duration grow by the same factor 8^n.
[Shadow.scaled](../../../Rule30/TrackLyricWestScale.lean) proves equivalence
of the complete Queue reports with the very same command count.

This extends to the one-cell path. Start in live mode at the chosen
q₀. Read only the first nonzero A/B pair in each command slot and
follow exactly the same increment law as the real reader.
[Shadow.measured](../../../Rule30/TrackLyricWestShadowRead.lean) and
[Shadow.replay](../../../Rule30/TrackLyricWestShadowRun.lean) prove that
this chain reaches 10 after m commands precisely when v reports at
count m. This statement concerns a restart of the live reader. The
clock of the actual reader starts in survey mode. The factor 8^n
scales the Queue events, while the later one-cell appointment dates
still use the slot formula.

[Shadow.fixed and Shadow.twin](../../../Rule30/TrackLyricWestShadowCM.lean)
specialize to arbitrary pairs of compiled CM2 instances. For example
on the divergent `example3` inputs x=0 with any y, every prescribed
nonnegative command count works for some late detached chain. The
true reader stays silent forever. The universal count claim uses v
equal to that many zeros. The stronger claim allowing every valid
CM2 input v keeps the genuine command count of v.

The small example above also admits a particularly close false alarm.
[Shadow.rows and Shadow.compare](../../../Rule30/TrackLyricWestShadowExample.lean)
prove equality of the entire moving rows and matching A/B readings
through the first nonzero pair. Here are the replayed dates for P =
16384. Both final highs are on the ray x = t − 36.

| Input | Live strobe q | Column | First nonzero A/B | Raw high t | Anchored reader |
| --- | ---: | ---: | --- | --- | --- |
| `1` | 57 | 33 | 10 | 16384 · 2^31138513165 + 4079616 | Reports |
| `11` | 9 | 33 | 10 | 16384 · 2^1342177549 + 3293184 | Silent |

Use `--detached Q` to deliberately bypass startup. The second and
third commands demonstrate the same 01, 01, 10 chain on different
rows of the one-rule program `1`. The first has strobe indices
0, 3 and 27. The second has 289, 313 and 505, exactly 289 + 8 q.

```sh
python3 -m research track_lyric_west --rules 0,10 --word 11 --detached 9 --live 1 --limit 9000000 --suffix 48
python3 -m research track_lyric_west --rules 1 --word 00 --detached 0 --live 3 --suffix 70
python3 -m research track_lyric_west --rules 1 --word 1 --detached 289 --live 3 --suffix 70
```

## Fixed clip tests at the prescribed site

[West.Cuts.noFixed and noTwin](../../../Rule30/TrackLyricWestTwins.lean)
rule out replacing the register by a fixed local clip test anchored
at the prescribed position x(t). For any finite duration and western
reach, the observer may inspect every site from x(t) minus that reach
all the way east at each tick of the clip. It may also use the
dyadic epoch log t and the clock t modulo any single fixed positive
integer. For both compilers there is a common y for which the two
`example3` instances x=0 and x=1 have opposite answers and exactly
the same set of these clips with their clock labels.

The [arithmetic argument](../../../Rule30/TrackLyricWestCuts.lean) uses a
repeated power of two modulo the chosen clock. The
[transfer theorem](../../../Rule30/TrackLyricWestReplay.lean) works even for
a whole infinite wedge from the current ray into the future. It
applies to every Queue program with any epoch-dependent lag that
falls below 1.5 log t by an unbounded margin tending to infinity.
This covers the path above since its lag is at most 3 + log(t)/8.
The result leaves open a finite-state listener accumulating history,
a listener using the exact tick within the epoch, and clips following
the path across an unbounded position jump.
