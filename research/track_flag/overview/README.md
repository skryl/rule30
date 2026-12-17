# Physical start flags and a stationary receiver for Twin.Fixed

The [fixed eight-phase interpreter](../../double_relay_bobbin_track/overview/README.md) and a stationary, self-clocking four-state receiver can share one unedited Rule 30 orbit. The initial row contains the actual literal tape. A first control problem is choosing which alleged start to accept. Every looping installation also carries arbitrarily late, complete halting histories for other compiled inputs.

**Two physical checks now reject all those starts.** The first takes one sample on a tick-only path. The second uses one bit of reader memory and a sequence of stationary observations. Both work on the full two-counter compiler. The external parser and subsequent command reader still choose when to sample the terminal signal. Delivering that signal to the stationary receiver remains open.

## Main results

| Lean theorem | Meaning |
|---|---|
| [Boot.veto](../../../Rule30/TrackFlagAlias.lean) | On the looping Example 3 input with first counter zero, for each bound D there is a genuine halting run of the input with first counter D+1 starting after D on the same physical row. It passes the time and finite parser checks and gives all five terminal observations. Both start flags reject it. |
| [Boot.permit](../../../Rule30/TrackFlagBoot.lean) | At every candidate's canonical start, the flag is high exactly when the candidate's universal interpreter register equals the one installed. |
| [Boot.admission](../../../Rule30/TrackFlagBoot.lean) | At any tick, combining the flag with the finite parser and time consistency check admits exactly the installed register at its unique canonical date. |
| [Boot.commands](../../../Rule30/TrackFlagBoot.lean) | Every admitted command is a genuine visit of the installed interpreter, and all genuine visits are covered. |
| [Boot.cm](../../../Rule30/TrackFlagBoot.lean) | An admitted terminal low occurs on the physical Rule 30 row iff the source CM2 instance terminates. |
| [Boot.supplied](../../../Rule30/TrackFlagBoot.lean) | Under a separate first-delivery hypothesis, the fixed stationary detector fires iff the source terminates. |

The obstacle is visible even with the actual fixed interpreter program, full initial state and arbitrary time bounds. In [Boot.available](../../../Rule30/TrackFlagAlias.lean) the false history includes its own canonical startup and a full TrackBeacon train. It needs neither a modified row nor a change of origin. Thus checking a legal sequence, even one that ends in a terminal burst, leaves an input ambiguity.

## Why one length identifies the installed input

[TrackFlagLength](../../../Rule30/TrackFlagLength.lean) uses the actual Twin compiler. For universal register n, the two identical banks plus seam and final marker have \(2\cdot 2^n+4\) letters. Each letter costs between \(S+16B\) and \(S+20B\) bits. Even the most expensive shorter encoding is strictly shorter than the cheapest encoding for a larger register. Consequently the length j of the packed binary word determines the whole compiled word. Different source descriptions that compile to the same register are equivalent here.

The literal input has length \(8j\). Let P be the single fixed binary payload. [Scale.msb](../../../Rule30/TrackFlagScale.lean) proves that the highest bit of the true initial age is

\[
g(j)=3(|P|+8j)+14.
\]

The calibration and every literal data bit can vary without changing this number. With \(r=2q+1\), the clock stride is \(2^{21}r\). Thus the launch falls in the half-open interval from \(L=r2^{21+g(j)}\) to \(2L\). The finite parser normally compares residues in a moving band. [Scale.exactTime](../../../Rule30/TrackFlagScale.lean) proves that the known top bit makes that comparison exact over the whole time range, ruling out later resets.

## One physical bit on a predetermined path

[Mask.interval](../../../Rule30/TrackFlagSelect.lean) describes every tick. Keep the common literal prefix through site 2,111,082. Starting at \(B=2,111,083\), install \(8L\) zeroes, one high, \(4L\) zeroes, the complete literal input and a final high. Everything farther east is zero. Define

\[
V(t)=r2^{\lfloor\log_2(\lfloor t/r\rfloor)\rfloor},
\qquad x(t)=B+t+8V(t),
\]

with integer log of zero taken as zero. The word operations are division by a fixed integer, a highest-bit index, a shift and fixed arithmetic. For every t,

\[
\operatorname{run}(x_0,t)[x(t)]=1 \iff L\le t<2L.
\]

In the frame moving to the right at speed one, the determining initial interval is from \(B+8V\) through \(B+8V+2t\). Since \(t<2V\), the earlier intervals end before the marker, the chosen interval sees it with empty space to its east and all later intervals start beyond the installed data. See [Mask.shines](../../../Rule30/TrackFlagMaskRay.lean) and [Mask.body](../../../Rule30/TrackFlagSelect.lean).

This path makes large eastward jumps. It is outside the origin's light cone and uses an exceptionally long, finite initial gap. It is a tick-only startup flag. The high interval by itself gives no halt answer.

## Stationary windows with one bit of reader state

[Scanner.once](../../../Rule30/TrackFlagTrailer.lean) keeps the literal input at site 13,243. For trial j put

\[
T=2^{24j+3|P|+32},\quad d=13245+8j.
\]

Observe the single column \(d+5T\) from T through \(5T+1\). Require continuous high through \(5T\) and then low. [Stripe.boundary](../../../Rule30/TrackFlagStripe.lean) proves that this forces adjacent initial highs at \(d-1,d\). The long high gives an alternating triangle to the west. Four consecutive alternating outputs determine their first predecessor, so at most three cells of usable width are lost per backward step. The falling edge fixes the left boundary. Conversely an initial alternating trailer of sufficient length realizes the whole window.

After the actual literal word install 01, the alternating word 10 repeated \(5T+2\) times and one final high. Earlier candidate boundaries land in an unused position of an eight-bit record. Later candidates have a low immediately before the proposed boundary. Exactly one trial fires.

[Scanner.remember](../../../Rule30/TrackFlagScanner.lean) is a single streaming Boolean. Its update, trial label and site depend only on the current tick, the previous Boolean and the current bit. [Scanner.compare](../../../Rule30/TrackFlagWindow.lean) proves that the result persists through all candidate starts of the current size for \(q<524288\). The observer jumps between stationary windows. This is a finite-state startup check, with no claim that a Rule 30 latch already implements this scheduling.

An auxiliary version in [TrackFlagAlarm](../../../Rule30/TrackFlagAlarm.lean) instead slows the reader by \(2^{3(d+1)}\) for the last installed site d. Every nonnegative initial cell reappears on its ray at each such epoch. A single aligned end marker and the leading bit of the absolute time then identify the unique allowed launch. This variant requires the input-dependent clock.

## Stationary receiver and missing delivery

[Schedule.station](../../../Rule30/TrackFlagStation.lean) uses turns of \(S=1,048,576\) ticks. Turn n reads **site 17 at time Sn + 13,577**. Only turns with \(n\bmod(2q+1)=2q\) can set the latch. At time Sm, site 18 records parity of m and site 11 records whether an earlier admitted high occurred. The western exterior is eventually periodic. The parity change supplies the active clock even after the latch sets.

[Schedule.sensor](../../../Rule30/TrackFlagStation.lean) covers every tick and the fixed column at −884. The 379 fixed probes or the dense 146,969-tick word match precisely at \(Sm+15,679\) with odd m and a prior admitted high. The detector itself never follows the reader.

[Mount.Supply](../../../Rule30/TrackFlagRoute.lean) asks that, until the first delivery, each admitted high agree exactly with a real terminal low routed into that slot. Extra lag in whole gate periods is allowed. [Mount.inCone](../../../Rule30/TrackFlagRoute.lean) puts the moving terminal sample inside the backward cones of the corresponding return contacts. Causal reach alone gives no transmission guarantee.

There are concrete failures of direct pickup. At period one, input site 34 high forces a false alarm even on the looping source. For the low start the second pickup is high in the replay. [TrackFlagPrefix](../../../Rule30/TrackFlagPrefix.lean) proves the shared literal prefix has 2,097,840 bits and covers the first three pickup cones. The finite observations below are external simulation results. Lean keeps them explicit as [Observed](../../../Rule30/TrackFlagPulse.lean) and [Third](../../../Rule30/TrackFlagGuard.lean).

| Period | Initial site 34 | Pickups replayed | First possible stationary test start |
|---|---:|---|---:|
| 1 | 0 | 01 | 3,161,407, exact under Observed |
| 1 | 1 | 1 | 1,064,255, unconditional |
| 3 | 0 | 010 | at least 7,355,711 under Third |
| 3 | 1 | 110 | at least 7,355,711 under Third |

The period-three window removes the two early false highs. Later pickups are uncontrolled.

## Reproduction

```sh
lake build Rule30.TrackFlagAlias Rule30.TrackFlagAlarm
make orbit_fast preload_fast
python3 -m unittest tests.python.track_flag.test_track_flag tests.python.track_flag.test_track_flag_start
TRACK_FLAG_FULL=1 python3 -m unittest tests.python.track_flag.test_track_flag
python3 -m research track_flag --full
```

The startup tests use small exponents for the general window and marker lemmas. The full native replay uses the actual B75 worker and common CM2 input cone. Neither attempts to enumerate the enormous compiled universal row. The Lean statements quantify over all configurations.
