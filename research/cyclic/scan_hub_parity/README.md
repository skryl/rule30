# A literal cyclic tag phase carried through repeated writes

Take the cyclic table `(0,10)`. Choose an arbitrary nonempty binary
word, follow each bit by a zero and add a final 01. The full input
has phase zero. Its first sweep appends a single zero for each high
bit, then the two-symbol sentinel 10. All input symbols are gone.

The generated zeros change the phase one at a time. When 10 reaches
phase zero, the one appends a zero and the remaining two zeros drain.
At phase one the 10 instead regenerates at the same phase forever.
Thus the phase at the end of the generated zero run distinguishes
halting from recurrence.

[The installer](../../../Rule30/CyclicScanHubMachine.lean) passes the first
literal bit to a real one-record scan and the remaining literal bits
to [Duet](../scan_hub/README.md). It does not count the highs. It does
not alter the hardware schedule based on the answer. For each later
literal, the same site first displays its occupancy bit, then a low
if occupied. After a reset it displays the phase after that generated
slot. The source command index advances only for an occupied slot.
[The source proof](../../../Rule30/CyclicScanHubParity.lean) identifies the
entire remaining tape after each such prefix. The slot observation is
a local encoding of a generated zero, with a separate occupancy bit.

The phase at the sentinel becomes a real input to Braid Relay. A NOR
with a low pin recognizes phase zero. Four further ticks put its
complement on the active-low Canal port. The first consecutive lows
at site −26 are detected on the very same orbit, including startup.
The other branch gives perpetual silence.

| Literal input | Generated tape | Prefix phases | First low pair ends |
|---|---|---|---|
| 10100001 | 0010 | 100 | 461937 |
| 10101001 | 00010 | 101 | Never |

```sh
make orbit_fast hidden_tile_pin
python3 -m research cyclic_scan_hub_parity 10100001
python3 -m research cyclic_scan_hub_parity 10101001
python3 -m unittest discover -s tests -p test_cyclic_scan_hub_parity.py
lake build Rule30.CyclicScanHubMachine
```

The simulation samples every detector tick to the positive date. The
Lean proof covers every tick indefinitely. The moving data path keeps
a single phase bit and consumes a finite collection of literal pins.
The source family has a fixed sentinel and unary generated prefix.
This does not establish general cyclic tag simulation.

## Causal and infinite extensions

[Report](../../../Rule30/CyclicScanHubReport.lean) gives the all-time detector
after an intervention whenever the altered orbit reaches the required
panel at the original contact date. [Rewrite](../../../Rule30/CyclicScanHubRewrite.lean)
applies this to either or both Duet writes at any selected stage.
Every later Duet, Bus and Relay operation uses the altered phase. A
single change at either write toggles this example's final verdict.
The ordinary source reduction makes no changes after launch.

[Endless](../../../Rule30/CyclicScanHubEndless.lean) separately connects the
same raw scan interface to any infinite Relay controller. On one orbit
every regenerated station contains the live saved bit, the requested
fresh pin and the reset latch. For an eventually periodic controller,
[Period](../../../Rule30/CyclicScanHubPeriod.lean) proves an eventual spatial
period on the initial west, shared by all records of the same size.
The period bound grows with the size. This infinite variant keeps
running the Relay program and has no terminal Meter stage.
