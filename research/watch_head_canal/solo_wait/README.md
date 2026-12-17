# A repeating listening state with a generated ninth decision

The [35-cell empty test](../solo_limit_four/README.md) cannot
miss four times in a row at 22-tick intervals. A different 92-cell
state returns at this same cadence. One Rule 30 row generates **eight
returns and then a westbound launch**. A single changed initial bit
gives thirteen returns, then a quiet lock. The receiver checks site
zero every tick for disagreement with its value 137 ticks earlier.

[Lean](../../../Rule30/WatchHeadCanalSoloWaitResult.lean) verifies both runs at
every starting site J ≥ 137, with every continuation east of the
512-cell patch. The listener moves east two sites per return. Site
zero stays fixed. Only the diagnostic third run edits a cell at
runtime.

**What remains.** The signal is generated in these test rows. It does
not yet come from the eight-rule tag queue. The general theorem has
no deadline and assumes a specified stream of real port words. The
examples prove finite returns. We have no way yet to keep this
listener open indefinitely or deliver the key at an unknown halt time.

## Exact return rule

Use the [Steer](../../quick_library/steer/README.md) plate west of the listening
site. Numbers encode bits from west to east starting at bit zero.

| State | 92 cells starting at the moving site |
| --- | --- |
| Listening | `0xe042ff139c3f7ff2a9c7f2a` |
| Intermediate bridge | `0x3542ff139c3f7ff2a9c7f2a` |

Let the listening site be j. At offsets 92 onward a word beginning
with any of the following prefixes leads to the intermediate bridge
11 ticks later at j+1.

```text
01      100     1111    00001   11001    00101   11101
001100  000001  001001  101001  0010000  1010001
```

The [table proof](../../../Rule30/WatchHeadCanalSoloWaitTable.lean) shows
these prefixes cover exactly 82 of the 128 seven-bit inputs. They
are necessary and sufficient for this particular bridge. The bridge
itself returns to the listening state at j+2 after another 11 ticks
for every eastern continuation. Every return uses the same row,
including its evolving eastern bits. Arbitrary sequences of return
words need not be physically realizable.

The other input we use is the 22-bit key `1110001000000100011101`
(`0x2e2047`). It produces [B followed by 001](../solo_retry/README.md)
at j+13 exactly 143 ticks later. This launches a packet west regardless
of any further eastern data. Changing only the key's first high to low
leaves a word starting with `01`. The listener then returns in 22 ticks.

## The unbounded conditional theorem

[Wait.detector](../../../Rule30/WatchHeadCanalSoloWaitStation.lean) applies to
every initial row with the listening state at J ≥ 137. At each time
22k when that state and its western plate are present at J+2k, assume
the eastern port has a return prefix or the full key. Under that
assumption, site zero breaks its 137-tick rhythm if and only if the
key occurs at some time 22k at J+2k+92. The moving samples are used
in the proof. The detector examines only the stationary history.
[Wait.silence](../../../Rule30/WatchHeadCanalSoloWaitStation.lean) keeps the
clock intact for all time if returns continue forever. Neither theorem
supplies the port stream.

## Two autonomous inputs and a causal check

[Records](../../../Rule30/WatchHeadCanalSoloWaitRecords.lean) specifies the
512 initial bits starting at J. The control flips offset 133 alone.
In both rows the same listening state is present at times 0, 22,
44, 66, 88, 110, 132, 154 and 176. At tick 176 the site is J+16,
so the first port cell is at J+108.

| Row | Cell at J+108 on tick 176 | Completed returns | Exit from A/B | First site-zero break at J=137 |
| --- | --- | ---: | --- | --- |
| Send | High | 8 | Launch C at 330 | 957 |
| Control | Low | 13 | Quiet lock at 407 | Never |
| Diagnostic edit on Send | High changed to low | 12 | Quiet lock at 385 | Never |

The diagnostic edit changes no other cell. Four additional returns
after the edit and permanent silence are proved in
[intervention](../../../Rule30/WatchHeadCanalSoloWaitResult.lean). The two
quiet cases eventually leave the return table. Their all-time
silence follows separately from the absorbing [quiet lock](../solo_armed/README.md).
The first-break date 957 is a raw observation. Lean proves occurrence
or permanent absence at every allowed distance.

## Reproduce

```sh
make orbit_fast
python -m research watch_head_canal_solo_wait
python -m unittest discover -s tests -p 'test_watch_head_canal_solo_wait.py'
lake build Rule30.WatchHeadCanalSoloWaitResult
```

The raw check enumerates all 4,096 eastern extensions of both states,
compares scalar and accelerated replays, and tests all nineteen
starting residues for the westbound route.
