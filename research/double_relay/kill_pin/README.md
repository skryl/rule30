# A live restart pin after the FIFO

Site **−303** can choose between a fresh nonempty round and exhaustion.
In an ordinary run the choice comes from two digits written before any
of an arbitrary older word has been consumed. Under the NAND program
the pin goes low exactly when both generated digits are high. Changing
either earlier write changes that physical pin, preserves every older
read, and suppresses the empty-word alarm forever.

The alarm compares four samples of **site −535** on every tick. Its
occurrence is equivalent to actual cyclic tag halting for all 625
possible restart tables in this family. No changes to the evolving row
are required. The interventions below test causality.

## The source and the two raw writes

Start with R(a)R(b)D1, where R(c) consists of c and its complement.
The four appendants 1, 0, 1, 0 write exactly two singleton digits.
D1ab waits at the end of the fourth deletion. Each bit of D is then
deleted under an empty appendant. The older 1 appends 1, giving ab1.
The next rules 0, 0010, 1 generate one of four payloads.

| Written ab | Payload | High positions, from zero | Last high |
|---|---|---|---:|
| 00 | 1 | 0 | 0 |
| 10 | 01 | 1 | 1 |
| 01 | 00101 | 2, 4 | 4 |
| 11 | 000101 | 3, 5 | 5 |

The program specifies a regenerated older word M of the same length
r as D. Its route gives an independent choice for each pair ab.
At that pair's last high i the appendant issues 5 − i zeros, and
optionally R(u)R(v)M1 for the next pair uv. At positions 2 and 3 the
appendant is empty. Consuming the padding ends the r + 14 source
steps with either an empty queue or the next full round.

The [Fresh construction](../port_fresh/README.md) gives the queue
order. This implementation changes the first packet orientation and
uses all six final positions to expose the payload highs while
keeping the empty label distinct. Each of the four active labels
encodes a pair. At a final position i, the two bits record the two
coordinatewise comparisons with that position's unique high pair.
Exactly one pair becomes 11, the physical label 2. A zero label is
reserved throughout for a source that has already emptied.

## The switch

Let P = 4r + 16 be the number of stationary packets per round.
Packet n is completed at tick 6566n + 663. A raw pin common to all
five-state tables is available four ticks earlier. Only the third
row below has a restriction on the output.

| Site | Tick | High exactly when |
|---:|---|---|
| −300 | 6566n + 659 | The output label is nonzero |
| −301 | 6566n + 661 | The output label is 2 |
| −303 | 6566n + 659 | The output label is 2, given the output is 0 or 2 |

Flipping the third pin exchanges labels 0 and 2. After two ticks
the second pin has changed. After four ticks the modified packet is
valid, and at the return the complete western program agrees for
all sites below −2. Lean checks all nine possible final map keys and
all five incoming packets, with an arbitrary eastern continuation.

At the first two completed writes, ticks **13795** and **33493**, read
site −301. Those two values are the inputs to the Boolean decision.
For every older bit d the four packets starting at offset 4j + 6
expose a, a XOR d, a, b on this same site. After the crossing the
generated digits are reused at offsets 4r + 7 and 4r + 8. During
the six final positions the second raw pin in the table gives each
payload high, including the padding.

For a truth table h, use a route that restarts with 01 if h(a,b)
is true and drains otherwise. For all sixteen functions the third
pin at **6566P + 659** equals h of the two earlier raw writes. The
same holds at every subsequent live round. Opcode bit 2a + b gives
the truth value, so NAND uses 7. For NAND, the 01 restart recurs
forever. Both originally written digits survive arbitrarily long
crossings before influencing that same restart site.

## The continuous alarm and two causal paths

At tick t ≥ 4781 compare the values at t − 4781, t − 4680, t − 101
and t on site −535 with **1, 0, 0, 1**. The only matches occur at
6566n + 6034 for packets n whose source round is empty. The test
does not need to know n, the program, or the length of D. The
[Flash word](../port/README.md) at −4904 gives a second exact
detector. Reading each source head individually uses scheduled
samples.

With D = 1 and M = 0, the first contact is at tick **131979**.
The default route drains on 11 and restarts every other pair
unchanged. Here are the first two possible column reports.

| Start | Separate single-site intervention | Contact | Reports |
|---|---|---:|---|
| 01 | None | 1 | None ever |
| 01 | −301 at 125417 | 0 | 137354, 143920 |
| 01 | −303 at 131979 | 0 | 137354, 143920 |
| 11 | None | 0 | 137354, 143920 |
| 11 | −301 at 125417 | 1 | None ever |
| 11 | −303 at 131979 | 1 | None ever |

The upstream edit is on the final payload bit. Its effect reaches
the contact **6562 ticks later**. The two intervention positions give
identical alarm histories on all ticks. On 01 the same intervention
can interrupt any later round, after arbitrarily many previous
returns. For the NAND program, one can also intervene on the first
or second singleton write in 11. Each of these much earlier changes
produces a high contact and permanent silence.

## Scope

Every ordinary input is an effective finite patch between two
periodic backgrounds, with patch length plus western period at most
46 + T + 2^(2T) for T = 6566(1 + 2P). All four inputs for a fixed
program and D share those backgrounds and differ only within −2
through 31. The control tape can depend on D and M. The two generated
digits stay live across the older section, whose data come from the
input and program. Only four distinct live contents survive between
rounds. An unbounded number of independently generated digits remains
open.

## Proofs and replay

Import `Rule30.DoubleRelayKillPinNand`. Names are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin`.

* `raw`, `gate`, `startRaw`, `startGate` give the generic table contact.
* `encoded`, `bound`, `initialCommon`, `measured`, `previous`,
  `faithful`, `detects` and `halts` give the ordinary orbit and detectors.
* `firstPin`, `corrected`, `preserved`, `interrupted`, `restored`,
  `chain`, `returned` and `sameAlarm` follow both intervention paths.
* `computed`, `olderUnchanged`, `control`, `nandGate`, `nandControl`,
  `nandHalt` and `suppress` connect the earlier writes to the pin.

```sh
lake build Rule30.DoubleRelayKillPinNand
python3 -m research double_relay_kill_pin 1 --later 0 --pair 01 --flip last
python3 -m research double_relay_kill_pin 1 --later 0 --pair 11 --flip contact
python3 -m research double_relay_kill_pin 1 --later 0 --pair 11 --logic 7 --flip A
python3 -m unittest discover -s tests -p test_double_relay_kill_pin.py -v
```
