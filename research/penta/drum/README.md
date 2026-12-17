# One repeating five-phase circuit with affine external delays

[Drum.affine](../../../Rule30/PentaDrumMatch.lean) proves an exact equivalence
between two-counter halting and one output of a fixed circuit. Each
visit uses the same circuit. It never needs to know where a generation
begins or ends. It processes a blank in exactly the same time as a digit.
The initial data are a finite train of packets. The physical row starts
from the fixed Dwell background and phase zero.

**The delays and assignments are external. Rule 30 universality is open.**
The row evolves by Rule 30 between assignments to one moving pin. A
solution still needs autonomous transport, a way of admitting the bits
without edits, and a fixed local detector. In particular, retaining the
current unmodified shield would block a signal from the uncontrolled east.

## One rule for all long wires

Let S be one plus the initial digit count. Let d be three plus the length
of the fixed payload. Each input has a marker pair and five data pairs.
Each pair holds a bit and its complement. The first S packets give the
input with a marked blank prepended. From then on, every child i produced
at visit j supplies the input at visit

    S + d × j + i       for 0 ≤ i < d

The first child takes a newly generated copy of its parent's marker.
Every other marker is low. All data pairs, including blanks, come from
actual cells of the controlled row. No compaction takes place.
The other wires are local to a visit or carry one pair to the next visit.
In particular, every long delay is specified in advance, independently
of all values seen on the row.


[Delivery](../../../Rule30/PentaDrumLine.lean) proves the formula from a FIFO.
[Connected](../../../Rule30/PentaDrumCircuit.lean) states the wiring equations
without an external queue operation. [Determined](../../../Rule30/PentaDrumMatch.lean)
proves that these equations have a unique solution. The replay builds the
entire event list by address arithmetic before the first tick. It still
has to retain arbitrary numbers of raw bits and copy them to the pin.

## What the row computes

Every block k begins at tick 39k, with the register origin at −18k.
Assign a constant or a literal bit to the cell just to the west, then
run 39 ticks. This removes the late writes used by the
[two-time input](../cord/README.md).

An [AND gate](../../../Rule30/PentaDrumGate.lean) starts and ends in phase zero.
For inputs a and b it takes the eight commands

    0  0  !a  !b  1  b  0  a

Here !a and !b are the other wires of the input pairs. The fourth block
gives the AND at relative site −1 on tick 8 and its complement at site 0
on tick 7. Exchanging those wires implements negation.

| Blocks within each visit | Purpose |
|---|---|
| 0–40 | Save the current phase to five pairs |
| 41–45 | Bring the register to zero using the saved bits |
| 46–53 | Output the previous empty flag AND the marker |
| 54–61 | Compute the previous empty flag OR the marker |
| 62–101 | AND that result with each of the five inactive data wires |
| 102–109 | Regenerate the marker using an AND with one |
| 110–114 | Restore the phase using the saved bits |
| 115 onward | Execute one [Rail slot](../rail/README.md) and generate d children |


The empty flag begins low. The marker starts a fresh test and reports
the previous test. A real digit clears the flag. The output stays low
on all unmarked visits. [The exact trace](../../../Rule30/PentaDrumSource.lean)
reports a drained generation at the first visit of the next one, with no
other highs. Subsequent empty generations keep reporting.

For payload length m there are 254 + 41m blocks per visit. The output
is the raw cell at relative site −1 on tick 8 of block 49. This is one
fixed offset per visit on a moving clock. It takes a separate argument
to obtain a stationary detector on the underlying automaton.

## Raw replay and an intervention

```sh
make orbit_fast
python -m research penta_drum 0 3 11
python -m research penta_drum 0 1 11
python -m unittest discover -s tests -p test_penta_drum.py -v
```

Both runs have markers at visits 0, 2 and 10. Only the first reports
at visit 10. With payload 3 and input 4 the first high is at visit 42.

The diagnostic test for payload 0 and input 3 changes one generated
low to a high at site −7525 on tick 16310. That change suppresses the output
at visit 10. Keep the intervention and disconnect only its first delayed
use on tick 71565, replacing that use by its original low. The output
returns. This finite test isolates a causal path through the external
wire. The altered packet need not remain a valid digit.
