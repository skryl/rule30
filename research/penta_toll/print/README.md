# Every differing record reaches the same alarm

Import [PentaTollPrintCoupled](../../../Rule30/PentaTollPrintCoupled.lean)
and [PentaTollTwist](../../../Rule30/PentaTollTwist.lean). All names below
are relative to `Rule30.Penta.Toll`.

The [Toll receiver](../overview/README.md) can accept a generated command
at every return. On the [Difference](../../penta/difference/README.md) family,
**each differing pair** gets its own report at the same station.
All other ticks are quiet. For example, the input words 001 and
100 make the alarm fire at 11,235 and 150,309, with a quiet
return between them. There is no reset or read time to choose.

`Chart.Two.linked` gives the exact three raw tapes and report
equivalence for the actual two-rule cyclic tag table (10, 0).
`Chart.Two.altered` compares a physical change to either input with
a physical change to one generated wire. Both invert the corresponding
report alone, even when other reports precede or follow it.

## From two independent cells to a command

For record i, add 69,537i to the following times. Coordinates are
absolute and the same on every return.

| Time | Site | Raw bit |
|---:|---:|---|
| 0 | −1 | x |
| 169 | −79 | y |
| 169 | −75 | recovered x |
| 343 + 156j | −155 − 72j | output column j, from 0 to 61 |
| 10,010 | −4,613 | x XOR y |
| 10,023 | −4,624 | generated command bit |
| 10,075 | −4,642 | delivered command bit |
| 11,235 | −23,669 | beginning of the simultaneous alarm |
| 11,561 | −5,590 | low exactly on a marked return |

Preparing a record reads just commands 7 and 23 of its source
frame. Each chooses a single bit in the shielded instruction list.
The compiler inverts these commands and the rest of the program
into a western initial tape. Consequently one change in the source
can change many initial cells. A diagnostic at the query itself
changes a single cell of the indicated row. The command list for
the 62 outputs is identical for all four input pairs.

Two query operations deliver four distinct packets. For each
output column a ten-turn permutation prepares one of four labels.
A two-turn key exposes the requested Boolean function five ticks
into the key, at relative site 1. Its action is injective on those
four labels. This leaves both inputs available for the next
projection. Three keys suffice for all 16 Boolean functions
([PentaTollChart](../../../Rule30/PentaTollChart.lean)). After 62 such
stages the remaining map selects the bit to send. The [physical
splice](../../../Rule30/PentaTollWire.lean) issues a command using this bit
and launches the corresponding report. This takes one Toll slot
including the two input queries.

## What the physical outputs mean

Let w be the original Difference word, and let N be its length.
The following fields are emitted in order within each record.

| Columns | Meaning |
|---|---|
| 0–23 | Original control commands |
| 24–41 | The 18 digits appended by these commands |
| 42–51 | Their next 8 or 10 output digits, padded with zeros |
| 52–57 | Six phases of the high heads in the 18 digits |
| 58–61 | Phases of the high heads in the next write, padded with zeros |

Column 33 is the differing bit. It also gives the correct lengths
of the two variable fields. The first terminal turn supplies the
26 original trailing commands and their 36 generated digits. A
repeating terminal turn supplies the remaining 18 second-generation
digits. Both terminal turns leave the detector quiet.

`Chart.Two.sweeps` reconstructs the original tape, the full tape
after N tag steps and the full tape after consuming that first
generation. The records interleave these generations. At tag step
N + 18i + 9 the actual head equals the command at −4,624. For this
table and family the source empties iff at least one such head
is high. `Chart.Two.toggle` and `Chart.Two.altered` distinguish
the following interventions.

* Flip x at the first query or y at the second query. All 62
  output bits equal those computed from the changed pair. The
  generated command is inverted.
* Flip the generated command itself. All 62 already emitted digits
  stay unchanged. The report is inverted just as in the first case.

The alarm uses either the same fixed spatial pattern as Toll or
the same 39 samples of one site at −5,590. The observer never
needs to assemble the source generations. This construction
concurrently projects the results of two whole sweeps and tests a
distinguished generated digit. It does not implement arbitrary
successive sweeps of an unbounded queue. The register keeps both
inputs for the projections. No claim is made that editing an
earlier output column itself writes to the generated command.

`Chart.Two.encoded` supplies a finite input with ultimately
periodic tails for each finite source word. The spatial period
can depend on that word. `Chart.reports` and `Chart.impact` also
cover arbitrary streams and arbitrary choices of the 62 Boolean
functions and reporting test on each return. The arbitrary-stream
claim permits an infinite supplied tape.

## A separate 59-query accumulator

[PentaTollBatch](../../../Rule30/PentaTollBatch.lean) uses the alternative
779-command device slot. Each operation j queries one literal b,
receives the previous result d and returns any function of d and b.
There are 59 real queries per return. The accumulator persists
between returns. For t = 69,537i + 169j and z = −78j, `Binary.contact`
proves the following quantities directly on the orbit.

| Time | Site | Value |
|---|---|---|
| t | z − 1 | literal b |
| t | z + 3 | accumulator d |
| t + 39 | z − 14 | b again |
| t + 39 | z − 11 | XNOR of b and d |
| t + 169 | z − 75 | selected Boolean result |

`Binary.edited` checks the complete detector history after a
one-site flip of any literal. `Binary.Pair.either` specializes to
the two-query XOR comparator with 57 holds. Here changing a single
operand changes only one report. A running XOR instead propagates
a changed bit through later turns.

## Replay

```sh
lake build Rule30.PentaTollPrintCoupled Rule30.PentaTollTwist
make preload_fast orbit_fast
python3 -B -m unittest discover -s tests -p test_penta_toll_print.py -v
python3 -B -m research penta_toll_print 001 100
python3 -B -m research penta_toll_print 0 1 --edit 0 y
python3 -B -m research penta_toll_print 0 1 --edit 0 wire
```

The [print replay](penta_toll_print.py) reconstructs the three
tapes from observed digits and checks them against independent
cyclic tag execution. The [accumulator replay](penta_toll_binary.py)
checks each individual gate. Both run every available one-site
window, full and sparse, and check the spatial pattern at the
predicted launches. Continuous exclusion for the entire infinite
orbit is proved in Lean.
