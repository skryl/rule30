# Five head samples replace the sweep clock

The [Beacon](../beacon/README.md) wire needed the start of every Track
sweep in phase 4. A finite shift register now detects the relevant
commands from the ordinary stream of popped bits. It consumes every
cyclic tag command and never receives a generation marker, sweep
number, lane, halting bound or future run time.

The result covers all finite two-counter programs with a single
[fixed Twin table](../../../Rule30/DoubleRelayBobbinTrackTwinSource.lean).
**The launch clock is still external.** The physical observer uses
Queue events on moving rows, with variable waits and a band whose width
can grow. The register is a finite mathematical decoder. A realization
of that decoder at a fixed Rule 30 station remains open.

## The test

Let `H[j]` be the head just before command `j`, counted from zero.
For every `i` divisible by eight, test

    (H[i+2] or H[i+3]) and (H[i+12] or H[i+13]) and !H[i+12+g]

Here `g = 256B+25` for compiler scale `B`. On fixed Twin,
`g = 16,777,241`. A positive test occurs exactly on inputs
whose two-counter computation eventually halts. A halting run has a
positive witness while the tape is still nonempty. A nonhalting run
reaches the first two pairs unboundedly often, yet every such gate
leads to a high phase-5 command instead.

## Why the pairs are unambiguous

In a sweep the two cyclic generations carry X and Y letters. On
four-bit boundaries X has its one in the first pair, Y in the second.
The spacer is four zeros. Every nonempty sweep finishes with a Y
letter and one spacer. The last Y therefore starts exactly 12 commands
before the next X generation. No other Y can be followed by an X at
distance 12. The modulo-eight phase makes this the start of the
true-half sweep. Beacon gives the selected head at offset `g`.
A high executes the full program rewrite. A low skips that appendant.

The [Lean register](../../../Rule30/CouplerGateRegister.lean) stores the last
`g+13` heads, including initially empty slots, and a phase modulo eight.
[Python](coupler_gate.py) remembers 12 recent bits and delays
one match flag per eight commands for `32B+3` flags.

## Physical samples

At a launch, find the current rank using the Queue blank-band test.
Wait for the first positive clearance. Complement the next-ray bit to
get one head. [Trace](../../../Rule30/CouplerGateWalk.lean) advances by the
existing physical Queue event. This interface accepts a row and fixed
dimensions. It has no access to a separate source program execution.
The fixed positive witness also has the [one-ray repeated physical
copies and veto](../../../Rule30/CouplerBeaconOrbit.lean) of the final bit.

The grammar and sweep proofs are in
[Pack](../../../Rule30/CouplerGatePack.lean), [Chunk](../../../Rule30/CouplerGateChunk.lean),
[Window](../../../Rule30/CouplerGateWindow.lean), [Head](../../../Rule30/CouplerGateHead.lean)
and [Match](../../../Rule30/CouplerGateMatch.lean). The stream reduction is in
[Pattern](../../../Rule30/CouplerGatePattern.lean) and [Result](../../../Rule30/CouplerGateResult.lean).
[Fixed](../../../Rule30/CouplerGateFixed.lean) and [Stream](../../../Rule30/CouplerGateStream.lean)
cover the moving physical test and fixed register.

```sh
lake build Rule30.CouplerGateStream
python3 -m unittest discover -s tests -p test_coupler_gate.py
```

The tests include 420 small literal program/input pairs, register replay
on an arbitrary stream, and direct Y-to-X handoffs for three
one-letter controllers. They check the source grammar and decoder.
The arbitrary-duration physical result uses the Lean proofs.
