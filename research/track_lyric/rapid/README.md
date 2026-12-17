# Reading actual Queue launches with a cubic clock

[Rapid.fixed and Rapid.twin](../../../Rule30/TrackLyricWestRapidCM.lean)
cover all finite two-counter programs and initial states on both
fixed eight-rule compilers. Each retains one unedited ordinary
Rule 30 orbit and the original finite encoding on blank tails.
A prescribed path provides one raw bit at each tick. The receiver
inspects selected bits in order, first surveying the input and
then following the actual commands. It never enumerates candidate
words, simulates the queue in advance or evaluates a calibrated tap.

The path and initial state are fixed across all the CM2 programs
and inputs of each compiler. The external reader keeps one integer q
and two Boolean flags. **The register is necessary for this specific
sampling schedule**, even when the full clock is available. A detector
using different observations may do better.

## The clock and the path

P is the fixed Queue panel period. Divisions round down and log
denotes floor of the binary logarithm, with log 0 = 0. At any raw
tick t compute

```
u = t / P
z = log(u / (131072 P)) / 3
h = 128 · 2^z
e = u / h
i = (e / 8) mod (P h)
x(t) = t − 3 − i
```

The same constant number of arithmetic operations suffices for
every tick. The only lookup parameter is P. The path does not
depend on the source, input length, register, earlier bits or a
choice of candidate command. With P a fixed power of two the
divisions and remainder use shifts and masking.

Each intended sample is labelled by a strobe q, a column i and a
subphase d. The inverse above recovers all three whenever
0 ≤ i < P h and 0 ≤ d < 8. Write k for the first even octal digit
**index** of q, starting at zero and including the first leading
zero. [The word formula](../west/README.md#what-an-elapsed-date-tells-us)
uses one mask and a bit length. The sample date is

```
h = 128 · 2^log(q+1)
e = 8 · (P h (q+1) + i) + d
lag = q + (7 if d mod 4 = 0 else 3) · 8^k
t = P · (h e + lag)
```

[Rapid.decode, cubic and small](../../../Rule30/TrackLyricWestRapidPath.lean)
prove the inverse, with q = e / (8 P h) − 1 and d = e mod 8,
and the bounds

```
(q+1)^3 ≤ t < 262144 P² (q+1)^3.
```

On an actual command k, the first nonzero A/B pair is on one of
the taps with index 3k+1 or 3k+2. It suffices to preserve all rays
strictly east of tap 3k+3. Their strobe periods divide 8^(k+1),
which divides h. The added h e strobes therefore preserve **every
bit inspected through the first nonzero pair**.
[Rapid.first](../../../Rule30/TrackLyricWestRapidPair.lean) proves this
without any condition on the later columns. The receiver stops
inspecting a command as soon as it has that pair.

## The two bits and the pending strobe

[Rapid.register](../../../Rule30/TrackLyricWestRapidGate.lean) starts with
q = 0 and both flags zero. Each column reads B first, then A. The
mode bit selects d=0,1 for the survey and d=4,5 for live commands.
The other flag holds B. The current column comes from t. The
[previous reader](../west/README.md) gives the formulas for
incrementing q and for the switch from survey to live mode.

| A/B | Survey | Live |
| --- | --- | --- |
| 00 | Continue to the next column | Continue to the next column |
| 01 | Consume a low | Consume a low |
| 11 | Consume a high, ignoring production | Consume a high and charge its production |
| 10 | Start live mode at the genuine first return | Report once on the raw high, then stop |

[Rapid.unique](../../../Rule30/TrackLyricWestRapidCM.lean) places the one
report strictly after the genuine terminal launch. If this launch is
at raw tick r, use q = r / P for the upper bound above. After k
commands the bound also implies t < 262144 P² · 512^k.
A nonterminating input never reports. [Rapid.all](../../../Rule30/TrackLyricWestRapidRun.lean)
applies to every cyclic table with a nonempty first appendant and
every binary input starting with a one.

The packed state is 4q + 2 live + B. Let F be 25 plus 8 times
the maximum Queue body value of any fixed appendant.
[Rapid.capacity](../../../Rule30/TrackLyricWestRapidStorage.lean) proves, even
for arbitrary raw bit streams,

```
log(packed state + 1) ≤ log(4 F) + 1 + log(t+1)/3.
```

The [longer calendar](../west/README.md) uses fewer bits,
O(log log(t+4)). Here the price of the shorter dates is more state
between appointments.

## Why the clock cannot replace this state

[Rapid.Scheduler](../../../Rule30/TrackLyricWestRapidSchedule.lean) allows
arbitrary changes of state at every tick, access to the entire tick
number and arbitrary processing of scheduled reads. It requires
following the exact request schedule and ignoring all cells between
those requests. At one common tick every length n+1 input has just
finished its last nonempty survey command and awaits the empty
scan. Different words have different next read dates. If two
controllers shared a state at that cut, they would take the same
silent steps up to the earlier deadline and request the same sample,
a contradiction.

* [Rapid.capacityNeeded](../../../Rule30/TrackLyricWestRapidLimit.lean) gives
  at least 2^n states for all length n+1 words beginning with one.
  The cut occurs before 2097152 P² · 512^n ticks.
* [Rapid.Code.finiteBound](../../../Rule30/TrackLyricWestRapidFixedLimit.lean)
  restricts the domain to genuine **Fixed** inputs for any one CM2
  program, with entry PC zero and both counters at most M. It gives
  M < 5N for N states. Vary x and choose y so that 11^x 13^y is
  between 11^M and 13 · 11^M. This requires only five possible
  dyadic ranks. Equal ranks give [equal tape lengths](../../../Rule30/TrackLyricWestRapidRank.lean),
  and [equal tapes force equal x](../../../Rule30/TrackLyricWestRapidCode.lean).
  For each rank the same cut argument applies.

These bounds concern this exact survey. They do not rule out using
additional raw bits, another path, or an observer with different
sampling dates. The compiler-specific statement has been checked for
Fixed. The generic all-word result also applies to the Twin table.

## Small raw replay

For the rules `0,10`, P = 16384. The two inputs use identical code
and initial register values.

| Input | A/B survey | A/B live | Reads checked | Last raw tick | Site |
| --- | --- | --- | ---: | ---: | ---: |
| `1` | 11, 10 | 01, 10 | 216 | 2089670245156274176 | 2089670245156274140 |
| `11` | 11, 11, 10 | 11 | 208 | 594907496487196180480 | 594907496487196180452 |

[Sample.real and Sample.silent](../../../Rule30/TrackLyricWestRapidExample.lean)
prove one report for `1` and permanent silence for `11`. The second
numerical run stops after its first live command. On `1` the measured
terminal column is 33 and the strobe is 57. Sample.calendar proves
the tick and site arithmetic for that column. The column itself
comes from the raw replay, which checks each shifted reading by
a measured return of its moving suffix and then verifies the
reduced observations with reversed bit packing.

```sh
python3 -m research track_lyric_rapid --rules 0,10 --word 1 --live 2 --limit 9000000
python3 -m research track_lyric_rapid --rules 0,10 --word 11 --live 1 --limit 9000000
python3 -m unittest discover -s tests -p 'test_track_lyric_rapid.py'
```
