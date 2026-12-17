# Five rules, two moving taps

The [five-rule compiler](../../../Rule30/PentaFive.lean) has a physical readout on a single unedited Rule 30 orbit. [Observer.fixed](../../../Rule30/PentaVisits.lean) proves that an arbitrary two-counter program halts exactly when one of its scheduled empty samples is high. The schedule is external and has two unbounded integer registers. A fixed local Rule 30 alarm is still open.

## What the orbit contains

A digit 0 through 4 is a five-bit block with one high, counting from zero on the left. [Binary.correct](../../../Rule30/PentaBinary.lean) proves that the following cyclic appendants implement the digit machine, including its final sweep of any leftover zeros.

| Command index modulo 5 | Append on high |
| --- | --- |
| 0 | `10000` |
| 1 | `10` |
| 2 | `10000` |
| 3 | `0` |
| 4 | One five-bit block per digit of the fixed program payload |

Each low drops one bit and writes nothing. On every live step the command advances, even on lows. For the [fixed source](../../../Rule30/PentaFixed.lean), only the encoded input varies. [Observer.layout](../../../Rule30/PentaVisits.lean) gives the literal initial row

```text
...000 10 [binary input] [fixed table header] 1 000...
```

Creating it requires no simulation. The reader knows the table and the input length, and can [recover](../../../Rule30/PentaObserver.lean) the input from the row. Its state holds the elapsed number of panel periods and the address of the next unwritten slot.

## Where to read

At command `n`, set `j = 3n`. From the current opening, wait one or three units of `P × 2^j` ticks, where `P` is the panel period. The choice comes from the [panel calibration](../../../Rule30/DoubleRelayBobbinTrackRetryMark.lean) at this address. Sample the cell at time plus ray `tap(j+2)`. It is high exactly on empty. A second visit after three units, on `tap(j+1)`, reads whether the head is high. Both queries finish before either query at the next command. All of these sites move.

The reader updates the elapsed count using the two samples and the current appendant. A high contributes one unit plus the scaled write cost, a low contributes three units, and an empty position contributes seven units to keep the queries aligned. [Observer.retry](../../../Rule30/PentaVisits.lean) allows the reporting step to ignore arbitrarily many commands provided it still checks arbitrarily late ones. Each report can be retried any number of times at intervals of eight units. The underlying reader still uses the undelayed samples to find subsequent commands.

Once empty, every later scheduled empty sample is high. This persistence applies at the designated visits. It does not imply a stationary cell has switched or that a detector can find those visits by local dynamics.

## Small physical replay

```sh
python -m research penta_visits --last 6
python -m unittest discover -s tests -p test_penta_visits.py
```

The [native runner](../../../native/penta_taps.cpp) uses AVX-512, AVX2 or scalar code and simulates five rows together. These test rows use [Observer.simple](../../../Rule30/PentaPhysical.lean), a shorter layout `10 [one five-bit block] 01`. The external reader supplies the program in this variant. The direct replay covers one-digit examples, not the full compiler. The runner has no access to the program or its halting status.

Each seed is evolved on its exact 192 rightmost rays. In this coordinate frame the next bit depends only on itself and two rays to its right. The observer uses proven ray periods to look up samples at very large dates. The command trace is checked against an independent binary interpreter. The default fifth appendant is `00010`.

| Input digit | Commands 0 through 6 | Explanation |
| --- | --- | --- |
| 0 | `1000010` | The high at command 5 was written at command 0. |
| 1 | `0100010` | The two-bit appendant is reread. |
| 2 | `0010010` | The high at command 5 was written at command 2. |
| 3 | `000100-` | Command 3 appends a zero. Command 5 consumes that zero. The empty tap first fires at command 6. |
| 4 | `0000100` | Command 4 writes the variable appendant. |

For digit 3 the first empty visit is at tick 1,073,741,825 and site 1,073,741,749. A dash means the empty tap fired. With `--payload ""`, digit 4 gives `00001--` on exactly the same short initial row. This is a direct demonstration of the work still being done by the external reader.
