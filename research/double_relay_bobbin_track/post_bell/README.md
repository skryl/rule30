# One fixed column on an input-independent calendar

[Script.universal](../../../Rule30/DoubleRelayBobbinTrackPostBellResult.lean)
gives a common sequence of times D(n,0) for every two-counter program
and input. On the one Rule 30 row installed for that input, **site 15
is high at arbitrarily late members of this sequence iff the program
halts**. Each round n offers n+1 redundant samples D(n,0) through D(n,n).
Picking any one per round preserves this equivalence.

The [repeated dispatch](../post_resume/README.md)
used a different clock for each input and the arrival time of each
flight. Here the observer needs only a round number. The sparse calendar
is still external. The western side of the initial row is unbounded
and prepared using two earlier moving reads per flight. Ticks outside
the specified probes remain unclassified. A finite autonomous alarm
remains open.

## How to synchronize every flight

Let T be the nominal time of the moving command and k its distance
east of 164. Every command has T divisible by 4. Adding a whole number
of retries delays the command by δ and moves it δ sites east. The new
arrival at the cycling register is

    E = T + 64360 k + 64361 δ + 482.

For command rank i the retry length is 4·2^r, with
r = log₂(clock period) + 3i. Take z = (T+64360 k)/4 and
q = −z·16866·10648^r modulo 21295. Then δ = q·4·2^r works.
Indeed 64361·16866 and 2·10648 are each 1 modulo 21295.
Thus [every E](../../../Rule30/DoubleRelayBobbinTrackPostBellPhase.lean)
is 482 modulo 85180, at a cost of at most 21294 additional retries.

The register changes every 17036 ticks. Its low cycle has five labels
and its high cycle has four. Every fifth boundary restores the low
label 10. That label has bit 15 clear, while all four high labels have
it set. [One bit at 15](../../../Rule30/DoubleRelayBobbinTrackPostBellTone.lean)
therefore suffices at E+85180 m for any m.

## Calendar and signal

The [calendar](../../../Rule30/DoubleRelayBobbinTrackPostBellPlan.lean)
starts with rank 40. Let B(i) bound the landing time for rank i with
both input lengths bounded by i. Define

    D(n,m) = 85180 (B(rank n)+m) + 482
    stop n = D(n,n).

Choose the next rank between stop n+1020 and stop n+1059 inclusive,
congruent to n+1 modulo 40. Begin installation at round
max(|P|,|w|), using the fixed interpreter strip P and its encoded input w.

At rank i, the [actual digit b](../../../Rule30/DoubleRelayBobbinTrackPostBellSource.lean)
was written by an earlier high command. Its launch site A and the
preceding four sites read 01u0b in increasing order. The initial
construction sets u using the conjunction of the earlier moving reads at
i−20 and i−10. These same earlier reads hold on the final row. The
result u AND b reaches 164 and then 15 at every nominated probe of
this round. Toggling the cell at A or A−2 at launch toggles the
corresponding gate input for all those probes.

A high thus requires the actual three-high halt test at i−20, i−10, i.
Nonhalters have all probes low from the initial installation round onward.
After a halt exactly one residue class of rounds modulo 40 is eventually
high. [Histories](../../../Rule30/DoubleRelayBobbinTrackPostBellLimit.lean)
supplies a finite patch with ultimately periodic western tail and blank
eastern tail for any finite number of rounds. Its entire ordinary history
from site −884 eastwards agrees with the limit through the last probe.

## Reproduce

The [small replay](double_relay_bobbin_track_post_bell.py) runs a short
Quiet source with four different appendants and both one-cell edits.
All four launch at (20820,165). Site 15 reads at 85662 and 170842.
Only the 101 case gives 11. Either edit there gives 00. The arithmetic
checks cover the alignment and the first global deadline, already a
48970-bit integer. The raw replay uses the short flights.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostBellResult
make orbit_fast preload_fast
python -m research double_relay_bobbin_track_post_bell
python -m unittest discover -s tests -p test_double_relay_bobbin_track_post_bell.py -v
```
