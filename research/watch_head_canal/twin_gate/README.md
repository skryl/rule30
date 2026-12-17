# Two computed bits drive one stationary clock

Run Rule 30 on the same 199-cell patch with three input sites.
The [Trio gate](../../cyclic/scan_twin/README.md) writes a timing bit and a veto
at tick 17. The [Split program](../meter_thirteen_split/README.md)
then runs on its four-letter input. Watch **site −3** every tick from
zero. The first **1001** ends exactly when the tape first empties.

| Initial bits uvw | Generated AB | Tape at tick 17 | First empty command | First 1001 ends |
| --- | --- | --- | ---: | ---: |
| 000, 001, 110 | 00 | 0110 | 11 | 71 |
| 010, 100, 101 | 10 | 1110 | 14 | 84 |
| 111 | 01 | 0100 | Never | Never |
| 011 | 11 | 1100 | Never | Never |

## Which cells make the decision?

The initial input sites are 35, 31 and 25 for u, v and w. All other
sites may stay fixed. At tick 17 site **26** contains A = u XOR v
and site **22** contains B = v AND w. Every combination occurs.
The installation computes neither answer in advance.

On a diagnostic copy of input 011, lower only site 22 at tick 17.
The first 1001 now ends at tick 84. Lowering only site 26 on a copy
of input 010 advances the event from 84 to 71. Raising only site 22
on that same input instead cancels the event forever. Lean covers
every one of the eight inputs and all four reassignments of AB.
Ordinary trajectories use no edits.

## The running tape and the alarm

The cyclic tag program is (0, 1, 01) on A1(!B)0. Sites 26, 24,
the complement of 22, and 21 supply that initial tape. The first
eight command ticks are 17, 18, 24, 25, 29, 31, 38 and 48.
The [readout](../../../Rule30/WatchHeadCanalTwinGate.lean) gives each payload
and occupancy cell. For example, at command four the initial tape is
gone. Site 16 supplies a zero if site 20 is low. Site 13 supplies a
one. Sites 15 and 14 supply 01 when site 18 is low.

From command eight on, the same three windows repeat every 13 ticks.
The commands within each lap are at offsets 0, 5 and 12.

| AB | Tick 58 | 63 | 70 | 71 | 76 | 83 | 84 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 00 | 01 | 1 | 0 | ε | | | |
| 10 | 011 | 11 | 10 | 01 | 1 | 0 | ε |
| 01 or 11 | 1 | 01 | 1 | 1 | 01 | 1 | 1 |

At offset zero, a high at −3 means empty. Otherwise a low at 6
selects the payload at 1, the payload at 3 is present, and a high
at 5 adds a final one. At offset five the payload at 4 is present
if 1 is low, followed by the payload at 2. At offset twelve the
payload at −2 is present, followed by the payload at 2 when both
−2 and 3 are high.

These slot reads check the computation externally. The alarm uses
only the four consecutive values at −3. Its first 17 samples are
`00011111011101110`. Starting at tick 17 it follows a 13-tick
rhythm until a high replaces an expected low. That high completes
the first 1001. Both vetoed inputs have the same entire infinite trace.
The proof checks the startup samples and all windows across tick 17.

## Raw installation

Use the phase-4 [Canal](../overview/README.md) field through −164.
Starting at −163 write the low 188 bits of the constant below, then
the 11 Trio bits at 25 through 35. Integers are low bit first.

```text
0x42F133034DAC51EA5287FB42C34A13D00B55EE18707397B
400 + 1024u + 64v + w
```

Everything east of 35 is free. At tick 17 the phase-4 field extends
through site 0. Sites 1 through 15 hold 0x1107 and 16 through 26
hold the next Trio with high control. The same receiver works
whenever this field and panel occur. Earlier detector protection
is proved for the stated 17-tick preparation.

## Reproduce

```sh
make orbit_fast
python -m research watch_head_canal_twin_gate
python -m research watch_head_canal_twin_gate 011 --set-pair 10
python -m unittest discover -s tests -p test_watch_head_canal_twin_gate.py
lake build Rule30.WatchHeadCanalTwinGateResult
```

[Board](../../../Rule30/WatchHeadCanalTwinGateBoard.lean) verifies the writes.
[Check](../../../Rule30/WatchHeadCanalTwinGateCheck.lean) covers arbitrary
eastern bits. [Tape](../../../Rule30/WatchHeadCanalTwinGateTape.lean) checks
every command through the first empty tape or forever.
[Signal](../../../Rule30/WatchHeadCanalTwinGateSignal.lean) proves the column
law and [Result](../../../Rule30/WatchHeadCanalTwinGateResult.lean) connects it
to halting and the diagnostic copies.

The two data-dependent decisions precede the tag run. This family
has four possible initial tapes and only two finite first dates.
The construction does not establish a launch from an arbitrarily
late queue event or general cyclic tag universality.
