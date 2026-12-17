# A computed gate result returns to the stationary writer

At tick 12 the answer of any [Braid gate](../shelf/README.md)
is present at site 21. At tick 60 that answer has selected the phase
of a [Seam writer](../../forward_loom/seam/README.md) at site zero. It can now
process any finite continuation. Changing just the answer cell at
tick 12 reverses the resumed phase, leaving the rest of the input
unchanged.

The western installation uses the opcode and the continuation only.
Changing the two operands changes only sites 31 and 23. All 16
opcodes have the same timing. The compiler never needs the answer.

## Try a NAND

```sh
make orbit_fast
python3 -m research forward_loom_braid_bridge
python3 -m research forward_loom_braid_bridge 0000111 --opcode 7 --a 0 --b 1
python3 -m unittest discover -s tests -p test_forward_loom_braid_bridge.py
lake build Rule30.ForwardLoomBraidWriter
```

The default command runs NAND(1,1) with the suffix `0000111`.
It also runs a diagnostic copy with one edit at site 21 after
sampling tick 12. All ordinary work is autonomous Rule 30.

| Tick | Physical event | Ordinary | Edited |
|---|---|---|---|
| 0 | Sites 31, 23 | 1, 1 | 1, 1 |
| 12 | Site 21 after the optional edit | 0 | 1 |
| 60 | Writer ready for free inputs | yes | yes |
| 64 | First contact at sites 0, 1, 2 | 001 | 000 |
| 160 | First populated slot finishes | writes 0001 | issues 11 |
| 161 | Site 0 | high | first missed high |

The ordinary run writes four 0001 records including the sentinel
contact. All odd ticks at site 0 remain high forever. On the edited
run the first consecutive lows begin at tick 160. Changing A to zero
in the initial seed gives a high NAND result on the ordinary run.

## What each gate does

The westernmost 22 cells of the gate occupy sites 1 through 22.
The adjacent nine-cell packet contains inputs A and B at 31 and 23.
Opcode f writes bit `2*A+B` of f as the new register. Twelve normal
ticks later the packet starts at site 13. The new register, eight
cells farther east, is the very cell used by the return path.

Two short masks per opcode specify the next 60 ticks at the west
boundary. Every odd tick must be high. On a low even tick an
additional constraint fixes the adjacent bit. The same masks fit
both values of each operand and either choice in the answer-cell
intervention. A period-155 exterior on the left and a blank right
exterior work throughout.

At suffix group i the input and phase meet at tick
`64 + 20*i` on sites 0 and 2, separated by a zero. The first
phase bit is the complement of the returned answer. A vacancy
changes phase. A populated slot in phase two appends 0001 behind
the unread train. A populated slot in phase zero issues the
marked 11. The sentinel supplies a final populated slot.

For a suffix with 2d zeros and n ones, a high answer gives the
first double low at `80 + 40*d`. A low answer keeps every odd
beat high. The detector can simply watch site 0 for two lows
without any supplied date or group count.

## Source correspondence and limits

The [Rejoin](../../forward_loom/rejoin/README.md) reference source uses a
63-group prefix to reach the state that starts the requested suffix.
The comparison uses that source with the gate answer as its phase
choice. Braid computes the choice directly. It does not physically
execute those 63 preliminary groups. The later optional 01,
actual 0001 writes and marked 11 issue agree with that source.
The raw replay checks the cyclic tag trace independently after
running the orbit.

This is an active return from one prepared gate. The result reaches
a working writer and can determine subsequent writes and the alarm.
The construction uses a blank eastern continuation of that gate.
Repeated returns of arbitrary old archive records, general cyclic
tag execution and an empty-tape alarm remain open. The mark here
is an issue of 11.

The Lean namespace is `Rule30.ForwardLoom.Braid.Bridge`.

| File | Main results |
|---|---|
| [Reconnect](../../../Rule30/ForwardLoomBraidReconnect.lean) | Entry tables for all operands, opcodes and answer-cell edits |
| [Handoff](../../../Rule30/ForwardLoomBraidHandoff.lean) | Common exteriors, independent raw switches, actual site 21 and transfer |
| [Signal](../../../Rule30/ForwardLoomBraidSignal.lean) | Quiet startup, first missed high, exact marked-source test and edited result |
| [Writer](../../../Rule30/ForwardLoomBraidWriter.lean) | The original Shelf gate, arbitrary later contacts and actual appends |
