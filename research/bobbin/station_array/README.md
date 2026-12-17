# Arbitrarily many generated records reach one fixed alarm

Choose any number of data bits. One Rule 30 row writes a record for
each bit into a distinct, initially blank site. At a single later tick
all the records coexist. For a fixed length and fixed leading operands,
different input words always give different vectors of stored cells.
A stationary 279-site detector tests the bits in order.

There is a direct causal test. Start a copy of a silent run at the
storage tick and flip **any nonempty subset** of the record sites.
The first alarm is now exactly the test of the earliest selected
record. The original run is unedited. No queue, gate table or
intermediate writes are supplied during evolution.

## Replay

Run these commands from the repository root.

```sh
python3 -m research.bobbin.station_array.bobbin_station_array 0000 --mask 0101
python3 -m research.bobbin.station_array.bobbin_station_array 101 --pair 11
python3 -m research.bobbin.station_array.bobbin_station_array 1 --source
python3 -m unittest tests.python.bobbin.test_bobbin_station_array
lake build Rule30.BobbinStationArrayResult
```

The [replay](bobbin_station_array.py) prepares the initial program once.
The four-bit example has initial operands 00, data 0000 and no ordinary
alarm. At local tick 13,056, the record sites in reading order are
5,168, 3,808, 2,448 and 1,088. Their values are 1010. The stored code
can depend on earlier inputs. The mask 0101 flips the second and fourth
records in a separate run. Its first alarm is at local tick 8,976 of
the next crossing.

The period in this example is P = 2^13662. The program uses the exact
inverse on the finite leading block to compute the forward result
across the long gap. Moving forward P − h ticks on this block equals
moving backward h ticks. Every inverse step is checked against its
forward Rule 30 update. This is a finite shortcut for the replay.
The [transport theorem](../../../Rule30/BobbinStationFlight.lean)
concerns unassisted forward evolution. The optional independent source
replay grows expensive quickly, so the example uses one data bit.

## Program and coordinates

Let the leading operands be p, q and the data word be s of length L.
Define the following local times for indices starting at zero.

| Event | Tick |
| --- | ---: |
| Two literal inputs arrive at site 1 | 8 and 552 |
| Their NAND arrives at site 1 | 5,992 |
| The conjunction is tested | 6,256 |
| Test of data bit i | T(i) = 7,616 + 1,360i |
| Common storage tick | S = T(L) |

Use P = 2^m with m ≥ S + 335. Select a crossing number N. For copy
k add kP to the tabulated ticks and (k − N)P to local site numbers.
The eastern background is zero and the western background alternates.
The installed inverse acts on a static instruction word and initial
operands. The [cone theorem](../../../Rule30/BobbinStationArrayLoop.lean)
shows that the complete input region in reach of the detector through
the last test is just the translated initial program.

Watch sites **−272 through 6** at every tick. On ordinary runs the
[complete schedule](../../../Rule30/BobbinStationArrayProgram.lean)
contains exactly these times.

* NP + 6,256 if p and q are both one.
* NP + T(i) for each i with s[i] equal to one.

There are no reports on the approach or after this list. The other
copies use the same gates at different positions. The detector stays
at the origin.

Each data bit selects a single keep or invert command in a five-command
sequence. At its test the eastern 278 cells of the detector are fixed.
The westernmost cell is the complement of the bit. At offsets 280
and 552 the complement and then the bit itself appear at site 1.
At offset 816 the bit controls whether a NAND can use the current
site 7. The next clear resets the flag. See the
[opcode proof](../../../Rule30/BobbinStationArrayWatch.lean) and
[gate proof](../../../Rule30/BobbinStationArrayLane.lean).

## Storage and intervention

At local time S, record i occupies local site S − T(i) − 272.
These sites are 1,360 apart. The last is 1,088. All are beyond
the initial occupied edge at 62 in the first copy. They reach
fresh addresses indefinitely.

* [Capacity](../../../Rule30/BobbinStationArrayRank.lean) proves
  injectivity on all 2^L ordinary input words at once.
* [Change](../../../Rule30/BobbinStationArrayChange.lean) follows the
  rightmost difference to the western edge of the detector. Everything
  farther east agrees at that instant. No earlier test can change.
* [Masks](../../../Rule30/BobbinStationArrayMask.lean) proves the
  exact first report for arbitrary subsets on the silent input.
* [Repeat](../../../Rule30/BobbinStationArrayRepeat.lean) shows that
  every distinct mask gives a distinct later vector of western-edge
  readings. Earlier changes can affect later readouts. The first
  selected test is the one guaranteed to reverse.
* [Result](../../../Rule30/BobbinStationArrayResult.lean) places
  arbitrarily many earlier banks beyond any chosen western distance
  and locates further banks arbitrarily far east on the same orbit.

## Five-rule source and limits

The original five-rule FIFO runs a circuit of 2 + 3L NANDs for
`(p AND q) OR any(s)`. The [source proof](../../../Rule30/BobbinStationArraySource.lean)
gives equal tape widths at equal input lengths and exact equivalence
between exhaustion and eventual alarm. The
[trace proof](../../../Rule30/BobbinStationArrayTrace.lean) matches
every input high and the first NAND high, in chronological order, to
actual cells. It uses the following crossing for the NAND sample.

The FIFO correspondence is a projection of selected commands. The
compiler handles a growing family of finite programs, with capacity
chosen at setup. Later crossings reuse the same logical data. This
does not establish a universal source, full command-by-command FIFO
simulation, or unbounded allocation of new independent bits from one
fixed finite input.
