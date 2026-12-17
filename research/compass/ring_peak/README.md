# Reading the Ring at record blank runs

The [original Ring](../ring/README.md) exposes the initial tape in order.
Observe the row every 32 ticks in the same moving frame as the Ring.
A ray at offset $r$ means physical cell $32t+r$ at strobe $t$.

* Starting at ray $-3$, count consecutive zeros to the left through the
  last zero before the first one. That one always exists on these rows.
* Keep a record if this count exceeds all earlier counts. Always keep
  the first observation.
* At each record read the five consecutive cells at rays 7 through 11
  using the Ring's existing [13-colour display](../../watch_head/pilot/README.md).
  Compare the last two record colours using this table. Emit on receipt
  of the second colour. Ignore every other pair.

| Slot | Zero | One | End of input |
|---|---|---|---|
| 0 | 8 → 9 | 10 → 11 | 0 → 1 |
| 1 | 11 → 1 | 4 → 7 | 0 → 3 |
| 2 | 7 → 3 | 12 → 8 | 0 → 9 |

Time gaps between records do not enter the table. No list of calibrated
taps, launch schedule, simulated queue or input length is supplied.
The observer needs an unbounded depth comparison. This remains an
external measurement of Rule 30, outside a fixed local detector.

## Two exact signals

For every three-entry phase table, the pair in its marked slot's **One**
column occurs exactly for marked events in the first pass over the
original input. This holds for any appendants. For instance, 12 → 8
detects a one in slot 2. A zero colour by itself can occur prematurely.
On input `11`, record strobes 3 and 55 both show zero. The first is
followed by colour 4 and the second by 9. End is reported at strobe 311.

For the pilot with rules `10`, `01`, empty and mark 2, pass each
emitted data bit to the [70-state classifier](../pilot/README.md). At
the end symbol, pulse exactly if its current state accepts. The pulse
is equivalent to a genuine marked pilot launch **on any pass**. This
includes `10` and `11`, which cannot mark on the first pass. It need
not coincide in time with the launch. The pilot has a regular marked
language and this construction establishes no universal source.

## Why the table works

Write $s=1+\mathrm{body}(w)$ for the initial clock, and let $k$ be
the exponent of two in $s+t$. The first one below ray $-2$ is at the
$k$th tap. Taps decrease strictly with $k$. A strobe sets a record
exactly when $t<2^k$. In that case the next record comes $2^k$ strobes
later. Both directions follow from divisibility and the preceding and
following multiples of $2^k$.

Record colours are $(s+t)\bmod 13$. The jump modulo 13 belongs to
$\{1,3,9\}$ exactly when $4$ divides $k$. At these selected records
write $k=4j$. For each $j$ there is exactly one such record, in increasing
order. Its clock is

* $16^j(1+\mathrm{body}(\mathrm{drop}_j(w)))$ for $j\leq |w|$,
* $16^j$ for $j>|w|$.

Indeed the indicated clock is an odd multiple of $16^j$ in the interval
$[s,s+16^j)$. The Ring digit formula puts it there even at the last
suffix, where the body is 12. The suffix residue gives the first colour
and adding $16^j$ gives the second. Beyond the end the first colour is
in $\{1,3,9\}$, so the table stays silent forever. The end symbol
arrives at strobe $14\cdot 16^{|w|}-s$, a consequence of the orbit and
never a stopping deadline supplied to the observer.

## Verification

* [Peak](../../../Rule30/CompassRingPeak.lean) and [Band](../../../Rule30/CompassRingPeakBand.lean)
  prove the record and residue-jump laws.
* [Round](../../../Rule30/CompassRingPeakRound.lean) and [Letter](../../../Rule30/CompassRingPeakLetter.lean)
  prove the suffix sequence, colour pairs and unique end event.
* [Mark](../../../Rule30/CompassRingPeakMark.lean) proves the exact first-pass
  correspondence for every three-entry program.
* [Flow](../../../Rule30/CompassRingPeakFlow.lean) proves the result for any
  state update on the letters. [Pilot](../../../Rule30/CompassRingPeakPilot.lean)
  proves the exact all-pass alarm and agreement with the Ring launches.

Run `python3 -m research compass_ring_peak 001 --bound 12`. The arithmetic check
compares record times, letters, slots and verdicts with suffix clocks and
direct pilot runs. Separately the physical replay starts from the common
Rule 30 seed, samples every intervening strobe through the observed end,
and checks all measured bits against the native light-cone runner.
