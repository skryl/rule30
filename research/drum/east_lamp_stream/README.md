# Independent input pins enter the moving queue

In addition to the two live [Lamp Gate](../east_lamp_gate/README.md)
records, every slot can now take a fresh bit on a physical Pitch pin.
An arbitrary sequence can be visible **simultaneously as literal cells
of the initial row**. Direct transfers return the bits in order on later
physical pins and lamps, with other records still in flight. A second
program uses these bits to control reversible updates to both records.
[Archive](../east_lamp_archive/README.md) combines the bits with the product
of the old records and supplies a sparse reader.
[Logic](../east_lamp_logic/README.md) uses four slots to write any function
of the two old bits and one incoming bit. On the unedited orbit every
command, wait, and input is installed before tick zero.

The three records carried together in a packet and the longer western
input tape serve different purposes. The growing input capacity here
comes from the west. Feedback of a growing number of *newly generated*
bits into the same tape remains open.

## One input slot

For slot j without extra pauses set K = 185 + 220j. Read the incoming
cell at tick 39K on site −1 − 18K. The next five commands select the
operation and determine whether the input is inverted. Each choice is
fixed before the run.
At the instant of admission, the full 720-cell register begins eleven
sites west of that pin. The cells at offsets 94, 67 and 11 carry
the previous front A, the pending bit B and the new input C.

| Observation | Tick in slot 0 | Site in slot 0 |
|---|---:|---:|
| Previous front pin | 3,510 | −1,621 |
| Previous front lamp | 3,596 | −1,657 |
| A, B and C together | 7,215 | −3,248, −3,275 and −3,331 |
| Eastern port | 10,452 | −4,319 |
| Stored result | 11,505 | −4,804 |
| B on the pin | 12,090 | −5,581 |
| Returning result on the pin | 20,670 | −9,541 |
| Returning result on the lamp | 20,756 | −9,577 |

Each ordinary slot adds 8,580 ticks and moves all sites 3,960 places
west. A pause after the write and storage readback adds 3,900 ticks
and another 1,800 sites west to later slots. The pause counts are
independent and can grow without bound.

Two western commands, 412547 and 409716, leave the same input packet
except for the pin. For either transfer, replacing this cell by V in a
separate orbit writes V or NOT V to the port 3,237 ticks later. The
incoming choice, the pending B and all future commands still have
their prescribed meanings. The experiment works for both routes and
all choices of A, B, C and V. A subsequent edit can do the same.

With direct transfers the next copy of this packet contains (B,C,D),
where D is the next offer. The live interface can be iterated from
every slot. `Pending.write` proves that assigning just the C cell
preserves A, B and the unused tape. `Pending.all` and
`Pending.arrival` prove the repeated transfer. `Pending.readWest`
recovers every more distant pending value from one simultaneous
western sample per remaining slot, using the known waits and an XOR
correction computed only from earlier samples.

## Literal initialization

For an arbitrary payload d, position j is visible at tick zero on site

    −10546 − 12540j − 5700 × (sum of pause counts before j).

These sites are the initial points of the rightmost rays to the
admission pins. The raw value d at each point arrives as d XOR F,
where F depends on earlier commands. The compiler obtains F by
checking that point with the next input temporarily low. It then
uses the direct route for F = 0 or the inverse route for F = 1.
The real pin is set up for d XOR F. Thus the port, storage cell,
returning pin and lamp all read d. No earlier payloads are needed
at observation time. Changing d has no effect on its own route choice.

Additional helper cells west of each source participate in preparing
the row. If two payloads first differ at j, the site given above is
the **rightmost** difference. Flipping only that initial cell reverses
the admission pin. A lone initial flip need not preserve the unused
commands. The separate one-site test at admission does preserve them
and reverses the resulting port and returning pin.

For finite payloads the compiler can continue with ordinary COPY gates
forever. The west is then ultimately periodic. As in Lamp the initial
sites +209 and +219 select the first pair. The east from +698 remains
arbitrary.

## Using all three records

A second pair of five-command routes performs a controlled XOR. Write
A for the slot's front lamp value, B for its pending record and d for
the literal control bit at the site's initial position. The compiler
cancels the same sign F as above. The next pair is

    (B, A XOR (B AND d)).

A low control swaps the pair. A high control gives (B, A XOR B), so
three consecutive highs restore both records. For any fixed control
stream, any two distinct initial pairs still give distinct pairs
after every slot. The new value appears on the eastern port, in
storage, and on the returning pin and lamp two slots later.
Replacing only the admission pin by V XOR F substitutes V for d
without changing the next B. The return changes exactly when B is
high and V differs from d. The formula uses the measured earlier
lamp value. This construction tests a single edit at the admission
pin, with the earlier lamp unedited.

## A limit on literal replication

[Bound.capacity](../../../Rule30/DrumEastLampBound.lean) gives a constraint on
another possible geometry. Suppose a full interval of n cells is
restored after p commands in the moving frame, with a common exterior
to its east. Suppose each new raw cell depends only on old cells at
most r sites farther west and any sites east, for r < 19p. This
includes literal holds, westward shifts, and local transformations
with that range. There can be at most 2^(19p) distinct interval states,
regardless of n. A rightmost difference advances exactly 19 sites
per command, so it must start in the last 19p cells or contradict the
locality of the restored interval. The restriction allows variable
durations and other encodings outside these hypotheses.

## Replay and proofs

Give literal payloads to `--payload`. For mixed programs the hexadecimal
digits are the [sixteen gates](../east_lamp_gate/README.md). Use L and H
for low and high pins with the direct transfer. Lowercase l and h
choose inverted transfer. U and V use the same low and high pins
for a controlled XOR, with u and v inverting the pin before the XOR
gate uses it. P, Q, p and q select the Archive operation. The optional `--pin` flips the specified slot's admission
cell. The payload 001101 compiles to LLlHLH and returns as the lamp
trace 00001101 from initial pair 00. With `--controlled`, payload 111010
compiles to VuVUuv and produces 01101010 from initial pair 01.

```sh
make orbit_fast preload_fast
python -m research drum_east_lamp --payload 001101
python -m research drum_east_lamp --payload 1101 --waits 1 0 1 2
python -m research drum_east_lamp --payload 111010 --controlled
python -m research drum_east_lamp --program HhlL --pin 1
python -m unittest discover -s tests -p 'test_drum_east_lamp*.py' -v
lake build Rule30.DrumEastLampStreamBank Rule30.DrumEastLampBound
PYTHONPATH=. python scripts/drum_east_lamp_stream.py | cmp - Rule30/DrumEastLampStreamTable.lean
```

The [entry proof](../../../Rule30/DrumEastLampStreamEntry.lean) checks all
routes and both values of the edited input. [Programs](../../../Rule30/DrumEastLampStreamProgram.lean)
and [physical positions](../../../Rule30/DrumEastLampStream.lean) permit
interleaving input slots, Boolean writes and pauses. [Queue](../../../Rule30/DrumEastLampStreamQueue.lean)
proves the repeated shift. [West](../../../Rule30/DrumEastLampStreamWest.lean)
establishes the inverse preparation law. [Bank](../../../Rule30/DrumEastLampStreamBank.lean)
proves `literal`, `finiteBank`, `firstDifference`, `sourceTest` and
`pinTest` in `Rule30.DrumEast.Lamp.Stream`. The same file proves
`recurrence`, `preserved`, `mixed` and `controlTest` for the controlled
operation.
