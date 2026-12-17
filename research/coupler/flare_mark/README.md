# A missed Flare contact and a literal 0110 write

A fixed station on a 27-cell installation misses its first data low, reopens,
and catches the next low after the queue has written all four bits of
`0110`. Changing any nonempty subset of those four bits changes the first
alarm time. The construction combines the [one-rule source](../../watch_head_canal/refrain/README.md)
and the [Flare receiver](../../compass_queue/flare_resend/README.md).

## Two autonomous rows

Take any natural number `n` and put `a = 9 + 13n`. The 143-cell Flare period
lies west of `a`. Place 27 bits starting at `a`, least significant first, and
zeros thereafter. Choose `0x62f6c78` for input one and `0x60f6c78` for zero.
Only cell `a+21` changes. Both rows carry the same one-rule program
`(0110)` starting at `a+24` and the same two-tick moving clock.

The positive input writes the literal flag on its first rewrite. The four
moving taps at offsets 19, 18, 16 and 13 initially read `1111`. At tick 170,
on the next logical row, they read `0110` at sites `a+189`, `a+188`, `a+186`
and `a+183`. The Lean proof checks both the queue parse and the actual four
cell values. For input zero the queue empties and the station stays quiet
forever.

| Tick on input one | Physical event |
| ---: | --- |
| 20 | The phase qualifies and data at `a+10` is low. The high gate at `a+9` blocks it. |
| 22 | The nine-cell station has returned to rest. |
| 31 | The gate opens and stays open at each subsequent sample through the catch. |
| 170 | The queue writes `0110`. |
| 1230 | The next qualifying data low produces the first pulse. |
| 1260 + 26n | Site 2 completes its first pair of consecutive zeros and breaks its heartbeat. |
| 1261 + 26n | The fixed spatial detector first sees `0011`. |

Waiting for consecutive zeros at site 2 is an exact alarm on these two
inputs. It needs no clock or deadline. The table gives the proved arrival
times.

## Isolating the four generated bits

For a causal check only, replace the four tap values at tick 170, leaving
every other cell and all earlier rows unchanged. Resume ordinary Rule 30.
The gate misses the same initial contact and catches the following one at
the dates below. The pair at site 2 completes 30 + 26n ticks later.

| First catch | Values in tap order |
| ---: | --- |
| 889 | `0011`, `0101` |
| 922 | `1010`, `1100`, `0000`, `0111`, `1111`, `1011`, `1101` |
| 999 | `0010`, `0100`, `1000`, `0001`, `1001` |
| 1230 | `0110` |
| 1571 | `1110` |

Flipping only the leading bit prevents the low at 1230 and delays the alarm
by 341 ticks. Each of the other fourteen replacements advances the alarm.
All sixteen histories eventually produce consecutive zeros. Consequently
the timestamp distinguishes the flag in this experiment, while an
unqualified pair of zeros alone cannot reject the altered histories.

The positive source already starts marked. The miss precedes its first
literal write. This example leaves open how to catch a signal first generated
at an unknown time by an arbitrary cyclic tag computation.

## Checks

`Rule30.Coupler.FlareMark.moves` covers every positive source step.
`exactReport`, `result`, `complete`, `unique` and `veto` cover the fixed alarm,
all replacements and the single-bit delay. The Python replay checks finite
orbits independently, including every replacement.

```sh
lake build Rule30.CouplerFlareResult
python3 -m research coupler_flare_mark
python3 -m unittest discover -s tests -p 'test_coupler_flare_mark.py'
```
