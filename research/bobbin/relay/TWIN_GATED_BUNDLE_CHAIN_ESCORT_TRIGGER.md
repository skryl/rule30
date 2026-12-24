# One raw cell activates an entire trajectory

At every genuine arrival, exactly **one** of a fixed set of raw
Rule 30 samples goes high. The sample at delay zero is the stop.
Each other sampled delay has its own fixed route. A high on that
slot alone suffices to choose the corresponding path. Even if all
other samples are ignored, the answer for that path remains exact.

The [earlier launch](TWIN_GATED_BUNDLE_CHAIN_ESCORT_LAUNCH.md) read
three fields to recover the residue, multiplier and constant. Here a
separate wire identifies each whole instruction, including its residue.
Everything can be read at one stationary site, the meeting cell, over
a fixed interval. The exact same bits also occur in the launch row.
No scan for the end of a field is needed.

**A route remains an external observation path.** Rule 30 supplies
the raw activations. No signal has been shown to propagate along the
whole selected path inside the cells. A clock probe also turns on a
first low. Their joint return selects the genuine next visit.
Every sufficiently large alternative argument gives an intact physical
instruction of its own along the clock return, so an unguarded
high does not prove that the program stopped. Intrinsic universality
remains open.

## Producing a single hit

An ordinary record spans 21796 cells. Preset one inserts a further
1687 cells. Start with the rear empty. At the chosen rank w, insert
one such record. This loads the rear to one. It is positive at the
very next plate and zero again at all later candidate plates.
The remaining preset of size G − 1 waits until record G, beyond all
candidates. Three ordinary compensation slots complete the frame.
Its duration, spatial width and net front gain agree with a
[balanced frame](TWIN_GATED_BUNDLE_CHAIN_BALANCED.md) exactly.

For j from 0 through G − 2 sample offset 23613 + 21796 j into
the frame, numbered from zero at its eastern end.

| Condition | Record | Offset within record | Bit |
| --- | --- | --- | --- |
| j < w | j + 1, before the extra length | 1817 | 0 |
| j = w | j + 1, occupied rear | 130 | 1 |
| j > w | j + 1, empty rear | 130 | 0 |

The early zero is bit 502 of the adapter. The other two cases use
a single plate bit. No assumption about the later wake is necessary.

## Wiring a command

Write i = d q + r. On a live instruction with next argument
a q + b, assign the following rank. All assignments below use
d = 4326 and A = 64 d for the fixed interpreter.

```text
h = 1 + r + d (a + A b)
w = 15 h
G = 15 d A² + 2
```

A stopped instruction takes h = w = 0. The frame for the initial
input is at phase zero. Translate the front reference 23614 cells
east of the pin, so the pin starts at site 408. The pulse for
address h appears 326940 h sites west on that same row. Equivalently,
take the pin at delay 326940 h, since the stock is preserved in its
moving coordinates at every required 15-tick multiple.

The one high among these samples determines a complete external
trajectory. For a live instruction use the same map H as in
[Launch](TWIN_GATED_BUNDLE_CHAIN_ESCORT_LAUNCH.md#motion-and-contact).
Take a direct hop from the firing time to H(r, b), then repeat the
stride H(d, a). The other probe follows a fixed first-low scan with
the initial 23614-cell correction, then visits H(i, m) for every
positive m. Contact is unique at m = a q + b. Even starting the data
hop on the firing tick leaves enough time for causal motion.
The new row carries that front value and the frame of its residue.
If the immediate bit there is low the process repeats.

The cost of one bit per complete action is large. The address bank
contains 331603795869696 live slots, including unused possibilities.
The last slot is at delay 108414545021638410240. The fixed western
period is 3897212488187631570174672 cells. The exterior to the east
of the finite input is zero. These are mathematical sizes.

## Verification

In `Escort.Trigger`, `pin`, `lamp` and `fixedPin` give the literal
cells. `pulse` verifies each trigger separately. `safe`, `position`,
`again` and `history` verify motion and the invariant. `alternate`
checks the ambiguity without the partner. `sole` verifies exactly
one sampled high at every genuine meeting. `detector` equates a
high at a joint visit with termination of the supplied two-counter
program.

The native stationary test uses two-sided periodic stock with
G = 32, reading all three sampled slots from each frame. A separate
forward replay uses a compact two-frame assignment with G = 3.
Pin 1 is the instruction (0, 4, 1) and pin 0 is stop. The replay
reads simultaneous spatial pins, the clock and the meeting on a
single loaded orbit. It advances from 2 to 5, where the meeting at
tick 2591985, site −1211043 has the high on pin zero. Neither
finite check materializes the full interpreter.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerFixed
PYTHONPATH=. python3 tests/python/bobbin/test_bobbin_relay_rail_twin_gated_bundle_chain_escort_trigger.py
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_trigger
```
