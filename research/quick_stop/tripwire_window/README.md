# A release window in the Tripwire loop

The [fixed Tripwire queue](../tripwire/README.md) has a repeatable
place to accept a stop signal. Every two successive laps of the loop
expose exactly the same 30 cells on the first lap. One changed cell
at site 29, or a swap at sites 26 and 27, is enough to cause a
particular delayed stop. These sites lie east of the tape and its
three selector bits.

**The site-26/27 swap occurs naturally on the moving-source run.**
It appears on tick 902 of the ordinary Rule 30 orbit, 22 ticks before
the write changes. There is also a separate 345-lap example with
344 opportunities to test the release. Its later unedited stop is
already encoded in its initial row. Neither result supplies an
indefinitely live Tripwire clock or an arbitrary-time halt sender.

## What is fixed during a loop?

At ticks 0, 22, 44 and so on, the stationary queue reads a singleton
one. Writing 11 lets it return to a singleton one in 22 ticks.
If this write **and the next one** both write 11, then the first
row has the original western field through site 0 and the bits
`0x2432328e` at sites 1 through 30, low bit first.

This is a necessary condition for two successive loop writes. Seeing
that prefix does not guarantee a second write of 11. The rest of the
row can still affect it. The argument covers every eastern continuation
of the Tripwire entrance, including infinite and nonperiodic ones.
The [finite check](../../../Rule30/QuickStopTripwireWindowCheck.lean) splits
the 26 admitted prefixes for a write of 11. The 24 with different
low 30 bits all fail the next trial. The remaining two differ at
site 31.

## What happens if a packet arrives?

Starting with the 30-cell prefix above, toggle any one set of sites
in this list.

| Sites toggled | New prefix |
|---|---|
| 26 and 27 | `0x2232328e` |
| 27 and 28 | `0x2832328e` |
| 29 alone | `0x3432328e` |
| 27 and 29 | `0x3032328e` |
| 27, 28 and 30 | `0x0832328e` |
| 27, 29 and 30 | `0x1032328e` |

No tape or selector bit changes on the arrival row. All six packets
force the same following commands and clock break.

| Ticks since arrival | Observable result |
|---|---|
| 0 | Read 1 and write 11 as usual |
| 11 | Read 11 and remove the first bit |
| 22 | Read 1 and write 10 |
| 33 | Read 10 and remove the first bit |
| 44 | Read 0 and delete it |
| 55 | The queue is empty for the first time in this sequence |
| 76 | Site 3 completes 11101 for the first time |

The clock stays on its original 11-tick rhythm through offset 75.
Even if the values at sites 32 and beyond are chosen afresh on every
tick, the same release follows. From offset 5 onward, site 31 is
free too. [Flow](../../../Rule30/QuickStopTripwireWindowFlow.lean) allows those
external disturbances only to prove robustness. The natural example
has no interventions. [Release](../../../Rule30/QuickStopTripwireWindowRelease.lean)
and [Trigger](../../../Rule30/QuickStopTripwireWindowTrigger.lean) apply the
local result at arbitrary eligible times and exclude earlier alarms.

## A natural arrival and its limits

The moving computation writes 100 on tick 154. As in Tripwire, we
can compare all eight possible settings of these three generated
cells and both settings of a later relay. On tick 704, site 63 is
high exactly for the word 100 unless explicitly overridden. On tick
902, the 30-bit prefix is `0x2232328e` whenever the relay is high
and `0x2432328e` whenever it is low. The unedited orbit produces
the high case. Its first alarm follows at tick 978. The other route
has its alarm at 1066.

The swap is sufficient for the earlier release. In raw comparisons,
swapping 26 and 27 in any low copy on tick 902 advances its alarm
to 978. Undoing the swap on a high copy also leaves the alarm at
978. Sites farther east still differ, so the swap alone does not
account for all influence from the moving computation.

## A longer waiting run

A separate finite initial word of 2,634 bits with zeros to its east
writes 11 for 345 laps. It writes 10 on tick 7590, empties on 7623
and reports on 7644. At tick 22j for any j from 0 through 343, a
single intervention can instead force the first alarm at 22j + 76.
This gives 344 distinct earlier dates. Each comparison is a
separate diagnostic copy. The single unedited orbit has one alarm.

[WindowResult](../../../Rule30/QuickStopTripwireWindowResult.lean) proves the
natural arrival, all relay settings, the long witness and all its
release opportunities. The two-site reversal comparisons are raw
experiments. The longer seed came from a packed AVX-512 search and
is reproduced as `LONG` in the runner and `sample` in the proof.
The local certificate and replay use the Lean kernel.

```sh
python -m research quick_stop_tripwire_window --all
python -m research quick_stop_tripwire_window --lean | diff - Rule30/QuickStopTripwireWindowTable.lean
python -m unittest discover -s tests -p 'test_quick_stop_tripwire_window.py'
lake build Rule30.QuickStopTripwireWindowResult
```
