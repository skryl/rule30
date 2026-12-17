# Harvest

**A single generated bit changes the next complete sweep from five digits to two.**
On an ordinary Rule 30 row, two independent initial sites select the variable-length
writes of the [Pace tag program](../heddle_pace_tag/README.md).
All four initial choices deliver **two full generated sweeps** to the same site.
A separate intervention test changes one of those generated writers. The four
older pending digits still arrive unchanged, then the changed output reaches
the same gate. The reader recognizes both sweep ends directly from the digits.

## Fixed installation and rule

Use the [Pace](../heddle_pace/README.md) western controller and
bits 0 through 171 of `0x63b9508018ea34b3be9087954c2bac044b4d7a6581e`,
least significant bit at site 0. Toggle sites 11 and 23 according to inputs
`a` and `b`, respectively. Their initial values become `!a` and `!b`.
Every site from 172 eastward is free. All inputs have the same western period,
fixed surrounding patch and enabled reader.

Read the four original digits `a,!a,b,!b` at the time/site pairs
`(1,12), (2,12), (3,24), (4,25)`. The tag system alternates appendants
`10` and `010`, starting with `10`. Each head is deleted and a high
head appends the current rule. Each pair therefore produces exactly one
packet. Write `W(1)=10`, `W(0)=010`. The first generated sweep is
`W(a) W(b)`. The second is `W(a) W(a==b)`. The length of the first
packet determines the rule phase at the writer inside the second packet.

| Input | First sweep | Last read | Second sweep | Last read |
| --- | --- | ---: | --- | ---: |
| 00 | 010010 | 78 | 01010 | 133 |
| 01 | 01010 | 67 | 010010 | 133 |
| 10 | 10010 | 67 | 10010 | 122 |
| 11 | 1010 | 56 | 1010 | 100 |

Each generated head appears at site 5 when sites −1 and 2 are both low.
Discard the initial enabled `10`. The remaining reads occur at ticks
`23 + 11k` for zero-based position `k`. A high causes eight zeros followed
by one at site 3, starting two ticks after the read. Sliding that window by
one tick finds every such signal and excludes false starts in the covered
interval. The tag comparison includes all low heads as well.

## Change a generated writer

Take input `00`. Its first generated high occurs at tick 34 on site 5.
Replace it by zero, leaving the rest of that row unchanged. Continue
ordinary Rule 30. No further intervention occurs.

| Observation | Original | Edited |
| --- | --- | --- |
| Live digit at tick 34 | 1 | 0 |
| Pending digits at ticks 45, 56, 67, 78 | 0010 | 0010 |
| Append from the changed command | 010 | empty |
| Next sweep at site 5 | 01010 | 10 |
| First bit at tick 89 | 0 | 1 |
| Site 3 signal starting at tick 91 | absent | present |
| Last read of the next sweep | 133 | 100 |

The high at tick 67 survives both cases. Its `10` moves forward by three
positions when the earlier `010` is suppressed. The edited path shows
`000010` followed by four successive `10` sweeps. Those last four come
from the actual repeated state with tape `10` and rule phase zero.
The proof follows all fourteen edited digits through tick 166.

The same end test applies to either trace. For the word read so far after the
frame, let `r` be one plus the number of highs in its first two digits.
The second original packet always contains a writer. The first has one
surviving writer exactly when one of the first two digits is high. Each
survivor writes one new high, with exactly one trailing low. Announce
sweep end `i` when the prefix contains `i*r` highs and ends in `10`.
This rule receives no input choice, edit flag or predicted length.

## Guarantees and boundary

The closed western controls, all-tick reader and continuing physical contacts
survive an arbitrary one-bit replacement at site 5 on an enabled turn of a
high Heddle receiver. After ten further ticks it again satisfies `Hold.Safe`.
On the concrete edited path the nine-tick detector has no extra contact even
across the change. After recovery, successive late signals are 22 to 55 ticks
apart for every eastern continuation.

The CTS guarantee is finite. With an all-zero free eastern tail the edited
row's next read at tick 177 is zero, although the next source digit is one.
The initial patch is a fixed witness for these four input settings. The
single edit is a diagnostic test of causal dependence. The result does not
supply an unbounded tag simulation or a general rewrite interface.

## Check

```sh
lake build Rule30.DoubleRelayBobbinTrackHeddleHarvestResult
python3 -m research double_relay_bobbin_track_heddle_harvest 00
python3 -m research double_relay_bobbin_track_heddle_harvest 00 --erase
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_heddle_harvest.py
```

All statements are in `Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest`.

| Lean module suffix | Main facts |
| --- | --- |
| [Harvest](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvest.lean) | `restart` for every opening input |
| [Source](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvestSource.lean) | `passes`, `authors`, `change`, `repeated` for the ordinary tag program |
| [Data](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvestData.lean) | `pins`, `independent`, `input` |
| [Read](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvestRead.lean) | `sweeps`, `throughout` |
| [Edit](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvestEdit.lean) | `change_at`, `edited`, `restored` |
| [Clock](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvestClock.lean) | `through`, `ordinary`, `changedClock` |
| [Contact](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvestContact.lean) | `alteredContact`, `again` |
| [Stop](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvestStop.lean) | `readEnds`, `editEnds` |
| [Result](../../../Rule30/DoubleRelayBobbinTrackHeddleHarvestResult.lean) | `retained`, `steered`, `shortened`, `descendants`, `limit` |
