# A one-way, three-cell halt detector

**Three adjacent cells per ordinary tick suffice on both fixed eight-phase CM2 interpreters.** The reader follows a time-only path. On each tick it either stays at its absolute position or moves right by one cell. Once it has passed a moving ray, it never returns to that ray.

[Reader.cm2 and Reader.twinCM](../../../Rule30/TrackFlagWalkReader.lean) prove that for every source table, initial state and cutoff C,

\[
  \exists t>C,\ \mathrm{hit}(t) \quad\Longleftrightarrow\quad
  \text{the source machine terminates}.
\]

Every report has an exact witness by [Reader.atTick](../../../Rule30/TrackFlagWalkReader.lean). On a nonterminating input the detector is silent from tick zero onward. No row edits, input-specific schedules or externally supplied command events are used. The initial patch and both blank tails are the original [Queue](../../compass_queue/overview/README.md) encoding of the full interpreter instance.

The [two-cell variant](../duo/README.md) reduces the input to a neighboring pair and the state bound to 193. It uses the same calendar and reports one tick later.

## What the clock and detector do

| Component | Inputs | Result |
|---|---|---|
| Arithmetic address | Tick t and the fixed interpreter constants | One site x(t) |
| Physical observation | Unedited Rule 30 at tick t | The bits at x(t), x(t)+1 and x(t)+2 |
| Fixed finite transition | Previous state and this triple | Next state and a report bit |

The [transition](../../../Rule30/TrackFlagWalkReader.lean) has one initial state and then nine bits of memory, at most 513 states. It stores the preceding triple, five Boolean stop indications and an armed bit. It receives no tick, position, velocity, proposal or program. A report does not affect the subsequent motion or the Rule 30 orbit.

The address has a fixed number of arithmetic operations for each of the two fixed interpreters, in the [PairRead wide-word model](../../track_pair_read/overview/README.md). The [packed computation](../../../Rule30/TrackFlagWalkClock.lean) fits within one sixteenth of the clock bit budget. The full address uses shifts, integer arithmetic, comparisons, bit operations and highest-bit indices. The dates remain exceptionally large. The reader is external, with the clock controlling *only* the address. It does not deliver an alarm to a stationary site or simulate a mobile detector inside Rule 30.

## Why a single blank window decides a trial

In coordinates moving at speed one, write \(X_t(i)=\operatorname{run}(x_0,t)[t+i]\). Then

\[
 X_{t+1}(i)=X_t(i)\mathbin{\mathrm{xor}}(X_t(i+1)\lor X_t(i+2)).
\]

If the same cell is zero on successive ticks, both of its eastern neighbors on the first row must also be zero. By [induction](../../../Rule30/TrackFlagWalkTriangle.lean), observing two adjacent moving cells at r and r+1 blank for m consecutive ticks from T is equivalent to the entire interval \([r,r+2m)\) being blank on the row at T. If the next eastern bit is high, it reaches r at exactly T+m.

Use the [PairRead candidate labels](../../../Rule30/TrackPairReadSlots.lean). The [repeat schedule](../../track_pair_read/beat/README.md) assigns each epoch e a ticket no larger than e. A valid ticket is the initial slot of its label and its proposal h must fit the output-length test. The date and duration use the actual epoch e. Let v be the concatenation of appendants selected by the ones of h, advancing the interpreter phase on every deletion. Write \(H=8^{|h|}\), \(M=|h|-|v|\), and let B be the low-digit-first octal encoding with digits 4 for zero and 6 for one. Define

\[
 N=16(e+1),\quad m=4(e+1),\quad r=-2-2m,
\]
\[
 T=P\big(3\cdot2^N-1-B(h)+8^M B(v)\big),\qquad F=T+m.
\]

Here P is the fixed Queue strobe period. With original initial word w, the stream phase at T is

\[
 3\cdot2^N+B(w)-B(h)+8^M B(v).
\]

If \(h=w\,v\), the phase is exactly \(3\cdot2^N\). The resulting reset covers the entire tested interval and an extra cell on its west. Conversely, a blank interval reaches past the tap of level \(3|h|+3\). Hence \(8H\) divides the phase. [Octal non-overlap](../../../Rule30/TrackPairReadAlgebra.lean) forces \(h=w\,v\), including when w is arbitrarily long. These implications are [Walk.result](../../../Rule30/TrackFlagWalkMatch.lean). Such an h exists exactly when the original computation reaches an empty tape. Every proposal has arbitrarily late labels.

## A path that never comes back

For a given t, the [epoch](../../../Rule30/TrackFlagWalkCalendar.lean) is
\(e=\max(0,\lfloor\log_2(\lfloor t/P\rfloor)/16\rfloor-1)\), using integer log of zero equal to zero. At the start of the epoch the moving offset x(t)−t is r+2. The path normally takes a unit step each tick, keeping that offset constant. A pause means the absolute position stays fixed for a single tick, decreasing the moving offset by one.

* In a valid epoch pause at T−5 and T−3.
* In a skipped epoch take \(T=3P\cdot2^N\) and pause at T−4 and T−3.
* In every epoch take the six final pauses at F, F+3, F+6, F+9, F+12 and F+15.

Each epoch consumes eight rays. From T−3 through F−1 the reader follows r. At F it moves onto r−1 in the moving frame. [Walk.speed, neverReturns, leaves and range](../../../Rule30/TrackFlagWalkRoute.lean) show that the path is nondecreasing in absolute position, leaves every fixed moving ray behind, and satisfies

\[
 -16-\lfloor\log_2(t)/2\rfloor\le x(t)-t\le -8.
\]

Only a valid epoch has two pauses exactly two ticks apart, by [Walk.genuine](../../../Rule30/TrackFlagWalkMotion.lean).

## Inferring the pauses from three bits

A speed-one arrival must satisfy the moving-frame update for some choice of the two unseen eastern bits in the preceding row. The [three-cell test](../../../Rule30/TrackFlagWalkTable.lean) checks whether such an extension is impossible. Only an actual pause can be indicated. An ambiguous transition stays silent.

The two opening pauses are guaranteed to be visible for every winning trial. At T the relevant suffix agrees with the one-tick program header. Right-to-left inversion recovers the literal header there at T−1. Its leading bits are 10, with zeros to the west. The previous row at T−2 must therefore be high throughout the relevant western interval. See [Walk.filled](../../../Rule30/TrackFlagWalkPredecessor.lean). Recovering one earlier strip takes only two unknown boundary bits. The two opening tests reduce to respectively 256 and 16 possible boundary assignments. [Walk.table4 and table2](../../../Rule30/TrackFlagWalkTable.lean) check them in the Lean kernel and [Walk.unlock](../../../Rule30/TrackFlagWalkKey.lean) applies them to the actual views.

Two detected pauses five and three ticks ago open the trial. The register remains armed as long as the current pair is blank. Its first nonblank pair disarms it. A report requires an armed reader, a nonblank pair and a detected pause on the current tick. Between T and F the genuine speed is one, so no report can occur there. At F the high source at moving site −2 has reached r whenever the preceding window stayed blank. Thus the trial cannot stay armed past F. On a winning trial the pair now seen at r−1 and r is 01. That change forces the stop test, so the reader reports on precisely that tick. The [register](../../../Rule30/TrackFlagWalkRegister.lean) and [exact report theorem](../../../Rule30/TrackFlagWalkResult.lean) handle all ticks, including ambiguous views and startup.

## Replay

[track_flag_walk.py](track_flag_walk.py) implements the separate clock and reader. Three observed bits are packed west to east with the western bit least significant.

```sh
python -m unittest discover -s tests -p test_track_flag_walk.py
```

The six tests cover all 64 pairs of old and current triples, all 272 assignments on the two inverse light cones, calendar validation, speed through complete groups of pauses and epoch boundaries, raw initial ticks, and full trial windows on two small programs. The window replay reduces the enormous timestamp by suffix periodicity, reconstructs the preceding six ticks by inversion where necessary, and evolves every intervening ordinary tick. The theorem for the full universal tables is the Lean proof.
