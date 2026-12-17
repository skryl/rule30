# A generated bit selects a command on every return

Two [queue bits](../march_duo/README.md) x,y and a programmed
bit b enter [three-place storage](../march_triple/README.md).
After any prescribed number of waits, a common reader generates
the high cell of the next 13-cell command. The other twelve cells
and the entire field west of them agree on all eight inputs.
The command returns a new pair, ready for another round.

| b | Command high bit | Returned pair |
| --- | --- | --- |
| 0 | NOT x OR y | x, XNOR(x,y) |
| 1 | x AND NOT y | y, XNOR(x,y) |

Both maps are permutations of the four pairs. In a separate
diagnostic orbit, reversing **only that high cell** changes the
returned pair in every case. The changed pair remains distinct at
every later round, even after arbitrary changes of programmed
instruction and wait count. Ordinary execution uses no intervention.

## How the command forms

Specify b and d ≥ 0 for one round. All positions in this table
are relative to the round origin. Words have their low bit west.

| Tick | Site | Event |
| --- | --- | --- |
| 0 | 0 | The current 24-cell queue holds x,y |
| 52 | −26 | Two KEEP passes have expanded the usable word |
| 61 | −42 | The next word starts with a 25-cell pad selected by b |
| 165+52k | −94−26k | The 50-cell record is present for every 0 ≤ k ≤ d |
| 217+52d | −120−26d | Two further KEEP passes expose a longer prefix |
| 241+52d | −117−26d | The 13-cell command begins here, ending at −105−26d |
| 371+52d | −169−26d | The returned pair supplies the next round |

The [insertion](../../../Rule30/MovingReelMarchPivot.lean) uses a nine-tick
scan with pad `0x924806` for b=0 and `0x9bb26a` for b=1.
Ten ticks after each storage boundary, sites 23, 41 and 42 of
that frame hold the following three bits.

```text
b XOR (x AND NOT y)
b XOR (NOT x AND y)
b XOR (NOT x AND NOT y)
```

Their majority recovers b. Undoing b recovers which of 10, 01,
00 was present, or 11 when all three results are zero. Thus all
eight triples remain distinct through the waits.

The [24-tick reader](../../../Rule30/MovingReelMarchPivotRay.lean) starts
21 cells west of the expanded record with pad `0x73926`. The
[command](../../../Rule30/MovingReelMarchPivotRead.lean) forms as `0x0552`
or `0x1552`, with the high bit equal to the complement of the
first observation above. Its 26-tick western trace is `0x2c49b66`
for every input. Four further KEEP passes complete the
[return](../../../Rule30/MovingReelMarchPivotStep.lean). Each
[round](../../../Rule30/MovingReelMarchPivotRound.lean) restores the
entire following program and accepts arbitrary eastern cells past
the certified input.

## Repeating pulses and the intervention check

The [program proof](../../../Rule30/MovingReelMarchPivotProgram.lean) starts
with two literal cells at sites 12 and 11. The first pair arrives
at tick 52 and site −26. Repeating b=1 and d=0 gives a high bit
at site **−131−169n** at tick **293+371n** as follows.

| Initial pair | Pair sequence | Command high bits |
| --- | --- | --- |
| 00 | 00 → 01 → 10 → 00 → … | 001001… |
| 11 | 11 → 11 → … | 000000… |

These exact [pulse and quiet theorems](../../../Rule30/MovingReelMarchPivotContact.lean)
refer to the indicated moving sites and ticks. They supply a
recurring control signal. The two pairs do not encode halting.

The diagnostic orbit starts at the generated command row with its
last cell inverted. It returns (NOT x, NOT x OR y) for b=0 and
(x AND NOT y, x) for b=1. In either case the later program field
is unchanged. The theorem `mismatch` compares the actual 24-cell
queue words at **all** subsequent round boundaries. Distinct
outputs cannot merge since each later return is invertible.

Each [finite program](../../../Rule30/MovingReelMarchPivotFinite.lean)
can use the same period-143 western exterior and a blank east.
For total ticks T and westward travel D the patch −D−32T through
23 suffices. [Eventually repeating programs](../../../Rule30/MovingReelMarchPivotExterior.lean)
give eventually periodic western fields shared by all four inputs.
The orbit computes the command bit and both live values. The
instruction and wait schedule remain installed in advance.
The construction still needs scalable live storage and a way
to select subsequent operations without prescribing a schedule.

## Replay

```sh
python3 -m research moving_reel_march_pivot 1 00 --turns 6
python3 -m research moving_reel_march_pivot 0101 10 --delays 1 2 3 0
python3 -m research moving_reel_march_pivot 0101 10 --delays 1 2 3 0 --veto 2
python3 -m research moving_reel_march_pivot 0 11 --full
python3 -m unittest discover -s tests -p 'test_moving_reel_march_pivot.py'
```

The [replay](moving_reel_march_pivot.py) checks actual command
words and western traces, three-site observations, scan paths and
returned pairs. The [tests](../../../tests/python/moving_reel/test_moving_reel_march_pivot.py)
cover all eight inputs, each diagnostic branch, mixed schedules
and both periodic traces. `--veto` selects the diagnostic flip by
zero-based round index. `--turns` uses a sufficient prefix of the
repeating installation and `--full` builds the complete finite patch.
