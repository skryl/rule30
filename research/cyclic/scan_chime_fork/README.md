# A generated bit that controls the stationary Chime alarm

Watch site **−4** for nine consecutive readings `000100111` from tick zero.
On the [original row](../scan_chime/README.md), the word occurs exactly
when the number H of ones in the input differs from the threshold K.
On a separate copy, invert **only site −6** at tick T+3, where

    T = 1258 + 7140 N + 1326 K

and N is the word length. Keep running Rule 30. Now the word occurs
exactly when **H ≤ K**. Both the site and date of this diagnostic
change are independent of the input values. The ordinary run requires
no intervention.

| Input | Site −6 at T+3 before edit | First start, ordinary | First start, edited |
| --- | --- | --- | --- |
| H < K | Unused | 1223 + 7140 N + 1326 H | Same |
| H = K | 0 | Never | T+1 |
| H > K | 1 | T+15 | Never |

These are start times. A listener receives the last bit eight ticks
later. In the middle row the qualifying window starts two ticks
before the edit. The edit can first affect the column at T+5.
The first four samples already agree with the start of the word.
The proof includes every possible window that overlaps the change.

## What happens at contact

At T, sites −46 through −15 have the same 32 bits whenever H ≥ K.
Immediately to the east, a tie exposes one of the incoming seam
prefixes. A surplus leaves an idle clock. After three ticks site −6
distinguishes those two cases. Its value determines whether there
will ever be a report. Changing that one value reverses the decision
in **both** directions.

* On a tie the edited column from T begins `0000100111`. The
  [finite check](../../../Rule30/CyclicScanChimeForkCheck.lean) covers all 235
  incoming prefixes and both choices for the next bit after the
  first nineteen. Nothing farther east enters those ten readings.
* On a surplus the edited column begins `011000110111100110100001`.
  At T+23 the alternating stripe has reached site −4. It holds the
  column high forever regardless of any farther input. See the
  [lock proof](../../../Rule30/CyclicScanChimeForkLock.lean).
* On a deficit the whole first report precedes this contact.

The [overlap proof](../../../Rule30/CyclicScanChimeForkCross.lean) rules out
an earlier start through the last three possible crossing windows.
[Controls](../../../Rule30/CyclicScanChimeForkDate.lean) proves both directions.
[Changed and comparison](../../../Rule30/CyclicScanChimeForkRise.lean) give the
exact first dates and the all-time rule for every threshold.

## Reproduce the comparison

Run `python3 -m research cyclic_scan_chime_fork 01` for a signed
[Rise](../scan_chime/README.md) walk or add `--threshold 1` to use the
literal binary word instead. The signed encoding doubles each
letter and uses the original length as K. In the following examples
the edit always occurs at tick 32473.

| Walk | Ordinary | Edited |
| --- | --- | --- |
| 00 | 29783 | 29783 |
| 01 or 10 | Never | 32471 |
| 11 | 32485 | Never |

[Replay tests](../../../tests/python/cyclic/test_cyclic_scan_chime_fork.py) check both
trajectories including the stripe and every intervening sample.
The infinite silence claims rely on the proofs. The edit demonstrates
causal control of an outcome detector. A separate physical source
that supplies a selectable edit during a general cyclic tag execution
remains open.
