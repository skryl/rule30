# One column sees the same word after two queue writes

The [27-cell Flare marker installation](../flare_mark/README.md) has a second
report on its ordinary positive orbit. Read the last 13 bits at **site 2**
and recognize `1011101010001` at any time. There is no external clock,
reset or intervention in the observer.

On the positive input the word starts at ticks 2641 and 16536, on
opposite sides of the second generated `0110`. On the negative input the
word never occurs. It contains consecutive zeros, which are forbidden
forever by the quiet Flare invariant.

## Generation and reception

The rows at site 9 are the same `0x62f6c78` and `0x60f6c78` used by the
original example. The one-rule program is `(0110)`. The positive tape
grows by the following ordinary rewrites.

| Tick | Tape | Receiver or moving taps |
| ---: | --- | --- |
| 0 | `1` | The input is high at site 30. |
| 170 | `0110` | The four literal tap values are `0110`. |
| 182 | `110` | The leading zero has been consumed. |
| 1230 | | A qualifying low at site 19 reaches the open port. |
| 2641 | | The first temporal word begins at site 2. |
| 2878 | `100110` | A new `0110` has been appended. Ranks 6 through 9 read its complement `1001` at sites 2899, 2895, 2894, 2891. |
| 16536 | | The same temporal word begins again at site 2. |

The two reads take place at the same physical location. No intermediate
synchronization is needed. The queue states use the Binary parse on the
ordinary orbit. The detector never uses that parse.

## Erasure and retry

The following diagnostics change specified cells once and then resume
Rule 30. Each list includes **all** starts of the word through tick 16712,
verified from the column through tick 16724.

| Changes as (tick, site) | Word starts |
| --- | --- |
| None | 2641, 16536 |
| Leading bit of the first write (170, 198) | None |
| Erase the actual first catch (1230, 19) | 16105 |
| Leading bit of the second write (2878, 2899) | 2641 |
| Erase the catch, then change the second leading bit | 16581 |

The erasure at 1230 changes the data low to high at the open port and
prevents its pulse. The 2641 report disappears. At tick 2878 every site
strictly east of 1667 is unchanged by finite propagation, including all
four new taps. The observer subsequently sees the identical word at 16105.
Changing only the second leading bit on this trajectory prevents that
report and delays detection by 476 ticks.

The positive source starts marked. The comparison proves dependence on
specific generated cells. It does not establish a unique transmission
path, an indefinite train of reports or a guard against arbitrary
unmarked tag computations. Only the quiet control has an all-time
absence theorem. The finite scan bound never enters the detector.

## Checks

`Repeat.generatedAgain`, `arrival`, `preserved` and `transmitted` cover the
second write and the erased contact. `Repeat.intact`, `retry`, `firstChanged`,
`nextChanged` and `delayed` exhaust the five bounded traces.
`Repeat.exact` proves detection iff the source is marked on both ordinary
inputs. All five packed computations reduce in the Lean kernel.

```sh
lake build Rule30.CouplerFlareRepeat
python3 -m research coupler_flare_repeat
python3 -m unittest discover -s tests -p 'test_coupler_flare_repeat.py'
```
