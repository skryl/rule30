# A nonregular alarm on every binary input

Install the four rules `01`, empty, empty, `1000` in [Bell](../overview/README.md)
and mark a one in slot 2, starting in slot 0. Three one-way read cursors
on the same record stream can now determine **whether this program ever
marks on any binary input**. The [earlier result](../../compass_queue/half/README.md)
covered the special family $(1000)^n$. That family also proves the full
language nonregular.

The detector makes a single pass through observations of the original
tape. It requires no launch clock, precomputed tap positions, width
measurement, bound on time, or simulated queue. Record comparisons can
span arbitrarily many sites and the cursors can separate without bound.
This is an external observer. Its verdict need not coincide in time
with a marked physical launch. The four rules remain a specific,
decidable example.

## Reading Bell without a launch schedule

This part works for **any table** and any terminal payload. Strobe every
32 ticks. Starting at ray $-3$, count the zeros going left up to the
first one. Keep the initial strobe, then each new strict record. Read
Bell's colour on rays 7 through 11 at each record.

Take two consecutive records. If the colour changes by $+1$ or $-1$
modulo 13, use the earlier record. Stop at the first selected empty
reading. The earlier record supplies the following raw observations.

| Observation | Ordinary cell at earlier strobe $t$ |
|---|---|
| End of input | Site $32t+2$ at tick $32t$ |
| Head data | Site $32t+15$ at tick $32t$ |
| Marked one | Site $32t+10$ at tick $32t+1$ |

Each reading is delivered at the later record, so only the previous
display needs buffering. A record whose stream clock has 2-adic
valuation $k$ is followed by the next record $2^k$ strobes later.
The colour jump is $2^k$ modulo 13. It is $\pm1$ exactly at multiples
of six in the valuation. Deleting one original bit advances between
consecutive selected records. In detail, the suffix launch at slot $j$
has valuation $6j$ and lies less than $64^j$ strobes from the start.
It is therefore a record. Valuations strictly increase on the records,
so none between it and the next suffix has valuation divisible by six.

These are the original suffixes. Appended bits need not be present
in these readings. The rest of the proof accounts for the marks
that only occur later in the tag computation.

## Which unit queues stay silent?

During the first pass, retain any first-pass mark in a flag. Each one
in slot 0 produces a unit $A=01$. Each one in slot 3 produces a unit
$B=1000$. These two units suffice to describe everything appended.
Let $q$ be the phase reached at the end of the pass.

* At phase 1 or 3 a later mark occurs exactly when some $A$ is present.
  At phase 3 a queue of only $B$ units can circulate forever.
* At phase 2 put one virtual $A$ at the start and consider phase 0.
  That virtual unit passes silently from phase 0 to 2.
* At phase 0 a leading $B$ is removed and $A$ appended. Two leading
  $A$ units are removed and $B$ appended. A leading $AB$ marks. The
  empty queue or a lone $A$ drains silently.

For phase 0 the complete list of silent queues is

$$
\varepsilon,\qquad B^i A^j,\qquad A^{2i}B^j
\qquad (i+j \text{ a power of two}).
$$

For sufficiency, the first shape passes to $A^{i+j}$ and the second
to $B^{i+j}$. The [halving proof](../../../Rule30/CompassQueueHalfSource.lean)
applies to both. For necessity, assign weight 2 to $A$ and 3 to $B$.
Each rewrite decreases weight by one. The last unit uniquely identifies
the previous rewrite. Both inverse steps preserve the displayed list.

## From nine modes to the alarm

A finite transducer keeps the phase, first-pass flag and one of nine
modes. Its output is a subsequence of the physical readings.

* If the units begin with $B$, produce a token per unit.
* If they begin with $A$, produce a token on each odd-numbered $A$
  of the initial run, then one per $B$.
* On the second change of letter enter an invalid mode and cease
  producing tokens.

The mode distinguishes empty, a single $A$, even or odd longer runs
of $A$, either parity followed by $B$ units, a run of $B$, a run of
$B$ followed by $A$ units, and the invalid case.

Three [one-way cursors](../../compass_queue/half/README.md#the-three-cursors)
run on the same token stream, with the empty suffix as their first
dark reading. The coincidence test signals for a positive number of
tokens other than a power of two. The front cursor also supplies the
final mode and phase. A retained first-pass mark always signals. For
odd phases use the presence of $A$ alone. With even phase, signal
when the mode is invalid for that phase or the coincidence test signals.

| Even phase | Modes allowed before the coincidence test |
|---|---|
| 0 | Empty, lone $A$, even leading $A$ run with or without trailing $B$, or $B$ followed by zero or more $A$ |
| 2 | Empty, lone $A$, or odd leading $A$ run with or without trailing $B$ |

On $(0001)^n$ with $n>0$, the phase, flag and mode are identical
for every $n$. The coincidence result alone distinguishes the marks.

## Verification

[Record](../../../Rule30/CompassBellHalfRecord.lean) proves the physical suffix
interface. [Unit](../../../Rule30/CompassBellHalfUnit.lean) and
[Quiet](../../../Rule30/CompassBellHalfQuiet.lean) characterize the rewrites.
[Modes](../../../Rule30/CompassBellHalfModes.lean), [Parity](../../../Rule30/CompassBellHalfParity.lean)
and [Scan](../../../Rule30/CompassBellHalfScan.lean) prove the finite scan.
[Path](../../../Rule30/CompassBellHalfPath.lean) and [Read](../../../Rule30/CompassBellHalfRead.lean)
link the observations to the coincidence controller and the actual
marked launch predicate.

```sh
python3 -m unittest discover -s tests -p test_compass_bell_half.py
python3 -m research compass_bell_half --bound 15
python3 -m research compass_bell_half --replay 1
python3 -m research compass_bell_half --replay 10
```

The arithmetic check compared all 65,535 tapes through length 15 with
direct execution to a mark, empty tape or exact repeated state. There
were 64,737 marked cases. The two physical replays use the zero-payload
specialization verified by the same theorem. On `1`, the selected
first-pass gate is silent and the detector signals. The actual mark is at
source step 2. On `10`, several unselected pulses occur but the
detector remains silent. Both replays checked the sampled cells and
intervening blank runs with the native light-cone runner. The full
program payload was used for the arithmetic check.
