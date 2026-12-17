# A five-sample early warning at site 20

On the [site 3 receiver](../free/README.md), monitor **site 20**
at every tick. Stop at the **first** of these temporal words.
The last tick of the word is the first deviation at site 20.

| Site 20, earliest sample first | What happens at site 3 |
| --- | --- |
| `11100` | First break exactly 27 ticks later |
| `01101` | First break exactly 35 ticks later |
| Neither ever occurs | Site 3 repeats forever |

The second case can occur only at tick 8 of the first trial.
After any positive number of misses the first case is the only
possible warning. No phase counter or trigger-site scan is needed.
The two words can be tested by asking for three central samples
`110` and different first and last samples.

Every input uses the usual fixed western field and initial
`0xa5a8e` at sites 1 through 20, with arbitrary cells farther east.

## Two local clocks

While trials miss, adjacent sites 19 and 20 repeat the following
eleven samples in time order.

| Site | Temporal rhythm |
| ---: | --- |
| 19 | `00011011000` |
| 20 | `11110110011` |

A fast first issue at tick 11k changes the site 20 bit from one
to zero at tick 11k + 5. A slow first issue changes it from zero
to one at tick 8. In both cases site 19 remains on beat up to and
including this first deviation. Neither five-bit warning occurs
on the waiting rhythm.

Five samples are sharp for reporting this instant with a fixed
window. Even the last **four pairs** on sites 19 and 20 ending
at the first deviation match those on the permanently quiet seed.
The matching window ends at tick 8 for a fast issue and tick 5
for a slow issue. A detector using additional memory or external
phase has different information.

On the late seed `0x21a5a8e`, the first 123 trials miss. The
first `11100` finishes at tick **1358**. The site 3 report
follows at **1385**. On the neutral seed the pair repeats forever.

## Irreversible loss on the pair

Starting at the warning, every **96 consecutive samples of the
pair** contain two different pair values eleven ticks apart.
After the site 3 break the bound improves to 61 samples.

This is a consequence of the local Rule 30 equation. If a pair
at positions i + 1 and i + 2 agrees with an earlier copy both
now and one tick later, then the original pairs at i and i + 1
also agree. Consequently a discrepancy on a pair forces one on
the next pair at the same time or one tick later. This works
for every time lag. Apply it sixteen times to move a site 3
discrepancy to the pair at 19 and 20, starting from the existing
45-sample guarantee. More generally every pair starting at
site 3 + n has a discrepancy within 45 + n samples after the
site 3 break.

The permanent bound here concerns the pair. Site 20 alone gives
the first warning. Its later words need not serve as additional
warnings. The unique site 3 temporal word remains `11101`.

## Verification

The Lean entry point is
[QuickStopFreeLeadSharp.lean](../../../Rule30/QuickStopFreeLeadSharp.lean).
The namespace is `Rule30.Quick.Stop.Free.Port.Lead`.

- `sense`, `through`, `breakAt` and `timing` give the local traces.
- `first`, `detector` and `equivalent` identify the first warning,
  site 3 report and loss of periodicity.
- `propagate`, `east`, `permanent` and `gap` give the pair bounds.
- `minimal`, `sharp` and `late` check the least period, window
  obstruction and late example.

```sh
python -m research quick_stop_free_lead
python -m research quick_stop_free_lead --seed 0x8a5a8e
python -m research quick_stop_free_lead --neutral
python -m unittest discover -s tests -p 'test_quick_stop_free_lead.py'
```
