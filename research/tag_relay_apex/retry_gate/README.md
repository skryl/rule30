# An autonomous miss followed by complete packet losses

Two fixed Rule 30 commands combine the [busy receiver](../busy/README.md)
and the [complete-loss channel](../../../Rule30/TagRelayApexLossBlank.lean).
Both generate the first `0110`, miss it on a closed gate, and catch
every later copy on an unmodified run. Both also recover after any
finite number of complete erasures downstream. They differ in what
a complete loss does to the next gate.

| | RetryGate | Reclose |
| --- | --- | --- |
| Ticks per visit | 17,208 | 17,036 |
| Two leading keys | 425737, 273464 | 244907, 523775 |
| Extra spins | 6 | 4 |
| Marked trajectory without faults | 11 → 1 → 8 → 9 → 5 → 5 | 7 → 8 → 11 → 9 → 5 → 5 |
| Ordinary cycle | 2 ↔ 15 | 3 ↔ 15 |
| Draining trajectory | 3 → 7 → 7 | 2 → 14 → 14 |
| First missed wire | 53,307 | 52,791 |
| First unedited report | 70,936 | 70,248 |
| Return after a complete loss | Phase 5, open | Phase 9, closed |
| Exact condition for eventual report on input `1` | Some visit ≥4 escapes a complete loss | Some visit 4+2k escapes a complete loss |

Each command uses the same remaining two landing keys, 234614 and 5467,
then thirteen spins before the extra spins. In each construction all
inputs and loss histories share the same command and periodic exterior.
The input selects only the initial register. The gate at −785 changes
through ordinary Rule 30 evolution.

## Where the loss occurs

Visit numbers begin at zero. Both constructions use the same stations.

1. At offset 1,683, sites −784 through −781 have a genuine `0110` on
   visit 3 and every visit thereafter on input `1`. The gate at −785
   is high on visit 3. This first miss is completely autonomous.
2. At offset 2,066, sites −877 through −874 have `0000` on a miss.
   An open gate forwards `0110` at those sites. A separate optional
   intervention can now clear the first high at −876 or both highs
   at −876 and −875. Attempts to clear an already silent row leave
   it unchanged.
3. The [two-pattern detector](../../../Rule30/TagRelayApexLossDetect.lean)
   watches only column −884. It accepts an intact `0110` and also
   the damaged `0010` by different trace patterns. Both report with
   start offset 2,104. Total loss and the closed gate are silent.
   The theorem checks every alignment, including all windows between
   visits, in both sparse and dense versions.
4. At the later 38-cell landing the observed phase is 6 on total loss,
   5 on either accepted pattern, and 9 on a closed gate. The physical
   landing consumes the message and prepares the following visit.

The full-loss guarantee is for clearing the forwarded word at offset
2,066. It does not cover arbitrary changes on the earlier wire or
other cells. The fault model describes interventions on the evolving
row. The first missed packet requires none.

## When a loss changes the next gate

The Reclose landing maps 5 to 5, 6 to 9, and 9 to 5. For every flag
visit, **the next gate at −785 is high exactly when sites 138 and 162
at offset 16,712 now read 1 and 0**. These are literal cells in the
current return message. Clearing both forwarded highs changes that
message to phase 6. The next `0110` arrives at a closed gate, and
the following one reaches an open gate. No fresh key or programmed
gate schedule supplies this extra miss.

Here is a Reclose run with the only interventions on visits 4 and 6.

| Visit | Gate | Original wire | Forwarded | After clearing | Return | Report start |
| ---: | ---: | --- | --- | --- | ---: | ---: |
| 3 | 1 | 0110 | 0000 | 0000 | 9 | — |
| 4 | 0 | 0110 | 0110 | 0000 | 6 | — |
| 5 | 1 | 0110 | 0000 | 0000 | 9 | — |
| 6 | 0 | 0110 | 0110 | 0000 | 6 | — |
| 7 | 1 | 0110 | 0000 | 0000 | 9 | — |
| 8 | 0 | 0110 | 0110 | 0110 | 5 | 138,392 |

Before its first report, Reclose has open opportunities exactly at
visits 4, 6, 8, and so on. If the first k of these are blanked and
the next survives, the first report is at 17036(4+2k)+2104.
Infinitely many untouched odd visits alone do not suffice. RetryGate
instead merges 5 and 6 into the same open state 5. After the first
autonomous miss, every surviving visit reports. In both machines the
gate closes on the first attempt and recovery from a finite loss
burst has no fixed limit on the number of erased copies.

## Source and checks

The same [four Siren inputs](../siren/README.md) are supported.
All proofs preserve the source head and complete four-pop writes through
arbitrary erasure histories. On input `1` the number of flags grows
without bound on the source side. The physical register groups later
flag trains together, preserving observations without their lengths.
The live ordinary input `10`, draining input `0` and empty input never
report. Arbitrary queue contents and more general channel faults remain
open.

```sh
make preload_fast
python3 -m research tag_relay_apex_retry_gate 1 --steps 8 --blank 4 5 --nick 6
python3 -m research tag_relay_apex_retry_gate 1 --steps 9 --reclose --blank 4 6
python3 -m unittest discover -s tests -p test_tag_relay_apex_retry_gate.py -v
lake build Rule30.TagRelayApexRetryGateRead Rule30.TagRelayApexRecloseFirst
```

The executable clears literal bits in the packed row and checks the
source after evolution. It also checks the untouched western continuation
and searches the raw column for both accepted patterns.

* [RetryGate.missed and attempts](../../../Rule30/TagRelayApexRetryGate.lean)
  connect the two physical packet locations.
* [RetryGate.physical and halting](../../../Rule30/TagRelayApexRetryGateRead.lean)
  give the common encoder, head, writes and exact delivery condition.
* [Reclose.gate_feedback and reclosed](../../../Rule30/TagRelayApexRecloseRead.lean)
  identify the message taps, next miss and subsequent open opportunity.
* [Reclose.physical, first_report and criterion](../../../Rule30/TagRelayApexRecloseFirst.lean)
  prove source preservation, exact first receipt and liveness.
