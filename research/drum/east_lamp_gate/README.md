# A computed write on the two-slot Lamp

The ordinary Rule 30 orbit now computes **any Boolean function of the
actual [Pitch](../../penta/pitch/README.md) lamp and the other pending bit**. In one
slot the [Lamp](../east_lamp/README.md) queue changes from (a,b) to (b,g(a,b)).
The computed bit appears at the eastern write port. An independent raw
cell reads it back before the next write. The pin then delivers b and
finally the computed bit. All four starting pairs use the same western
control, and the schedule can change the function at each slot.

[Stream](../east_lamp_stream/README.md) interleaves these gates with
new physical input pins and independently chosen pauses.

There are two data bits. Neither an unbounded queue nor a stationary
alarm follows. This is a moving register on one ordinary orbit. All
comparisons that alter a cell during evolution are separate diagnostics.

## One mixed program

Give the gate by the hexadecimal digit whose bit at index 2a+b is its
answer. Thus 7 computes NAND, 6 computes XOR, and c copies the lamp.
Start both cells high and execute 767c.

| Slot | Pin and lamp | Pending | Gate | Port | Next pair |
|---|---|---|---|---|---|
| 0 | 1 | 1 | NAND | 0 | 10 |
| 1 | 1 | 0 | XOR | 1 | 01 |
| 2 | 0 | 1 | NAND | 1 | 11 |
| 3 | 1 | 1 | Copy | 1 | 11 |

The first zero is generated during evolution. The next XOR uses it
before it reaches the front of the queue. In a comparison run, set
the first port to one. The next XOR then writes zero and the third
pin is high. The same physical storage has a second diagnostic at
the source lamp. Flipping it changes the first NAND on input 11, but
leaves the first NAND on input 10 unchanged because b is low.

## Readout and timing

As in Lamp, vary only the two cells at +209 and +219. The initial east
from +698 is arbitrary. Add 8,580j to each tick and subtract 3,960j
from each site to obtain the coordinates for slot j.

| Event | Tick | Site | Value |
|---|---:|---:|---|
| Pin | 3,510 | −1,621 | a |
| Lamp | 3,596 | −1,657 | a |
| Write port | 10,452 | −4,319 | g(a,b) |
| Storage readback | 11,505 | −4,804 | g(a,b) |
| Next pin | 12,090 | −5,581 | b |
| Next write | 19,032 | −8,279 | Next instruction's result |
| Returning pin | 20,670 | −9,541 | g(a,b) |

A slot consists of 660 commands of 13 ticks each. The first 329
commands are shared. The lamp emission occurs in command 51. After
the first 329 commands, eight cases have known 729-cell prefixes,
covering both inputs and both choices of the diagnostic flip. Only
commands 329–334 vary with the gate. After a further 244 plain
commands, the full port packet agrees with the existing Lamp port
for (b,g(a,b)). The last 81 commands restore the 690-cell queue
interface with all unread instructions intact.

## Longer waits

Insert any number of 100-block pauses after a write and its storage
readback. Each pause moves all later observations 1,800 sites west
and 3,900 ticks later. It preserves both bits. The first cell at
−4,804 still confirms the original write at tick 11,505 when waiting
after the first slot. With one pause after slot 0 and three after
slot 1, the second pin reads b at tick 15,990 and the third reads
the computed bit at tick 36,270.

The proof of `delayed` accepts arbitrary wait counts between three
consecutive instructions and preserves the unread program. It uses
the same physical port and recovery circuit for each set of 100
commands. The infinite periodic-control theorem above concerns the
regular 220-block slots. These pauses are chosen in advance.

## Verification

[GateCheck](../../../Rule30/DrumEastLampGateCheck.lean) checks all 128 cases
by exact prefix bounds. In [GateProgram](../../../Rule30/DrumEastLampGateProgram.lean),
`active` proves the queue invariant by induction for all slots.
`periodic` shows that an ultimately periodic program gives an
ultimately periodic west. A finite program followed by copy slots
is one example. The control is set in advance and independent of
the two input bits. [Gate](../../../Rule30/DrumEastLampGate.lean) gives
`visible`, `pitch` and `feedback` on the unmodified orbit, and
`diagnostic` for a one-cell lamp inversion.

The replay checks a finite prefix and reports the lamps, ports and
pair history. Rebuild the certificate table independently from the
six-command choices with the final command below.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp --program 767c
python -m research drum_east_lamp --program 767c --writes 1
python -m research drum_east_lamp --program 767c --flip 0
python -m research drum_east_lamp --program 767c --waits 1 3 0 2
python -m unittest discover -s tests -p test_drum_east_lamp.py -v
lake build Rule30.DrumEastLampGate
PYTHONPATH=. python scripts/drum_east_lamp_gates.py | cmp - Rule30/DrumEastLampGateTable.lean
```
