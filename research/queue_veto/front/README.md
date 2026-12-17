# An incoming parity signal on a unit-stride Binary queue

For every finite label, the cyclic tag program **(10, 0)** generates
a second tape whose first bit is the parity of the entire label.
On the same Rule 30 orbit, a chain of physical XOR stages produces
that bit and sends it west. A stationary detector watches sites 0
and 1 on every tick from initialization. It first sees **01** after
the queue drains, and stays silent forever if the queue runs forever.
A failure of the 13-tick rhythm at site 0 gives the same verdict.

This [Lean result](../../../Rule30/QueueVetoFrontResult.lean) strengthens the
[earlier parity example](../parity/README.md). The fixed installation
uses one tick per Binary strobe. It needs neither a count of high bits
nor a search for the head tap. Its timing still uses the encoded
initial tape age and reserves one late contact. The XOR stages compute
the verdict in parallel with the queue. There is no general alarm
for an unknown halting command here.

## Two generated tapes

Split the label into a bit b and a suffix w of length n. Normalize
the empty label to a single zero. Write P(v) for a zero before
each bit of v, and ! for complement. The initial tape is

```text
0^(8n+6)  P(w)  b 1 !b 0  P(!w)  (01)^(n+1)
```

After K = 14n + 12 commands, every original bit has been consumed.
If w has r ones, the new tape is

```text
0^r  b !b  0^(2n+2−r)
```

The sole one reaches phase zero exactly when the label has odd
parity. At M = 16n + 16 the second generated tape is **10** on odd
parity or **0** on even parity. The first returns every two commands.
The second drains on the next command. Every genuine command has
a Binary parse, and each live move has a unique duration.

## What is prepared

Let A = 2^M. Compute E by summing (1 + digit) times 2^i over the
initial source tape, starting with i = 0 on the left. Double this
sum and add five. The two possible second-generation times are
7A − E and 13A − E. The installer uses the same formula on both
branches. It performs the following finite, potentially expensive
preparation.

1. Build a [Duet chain](../../../Rule30/CyclicScanDuetChain.lean) with literal
   pins w, starting with the complement of b at moving site 16(n+1).
   Place header 100 just east of it. Use one extra low-pin gate to
   expose the result after G = 9n + 10 ticks.
2. Use triangular inversion to stage this chain at 7A − E − G.
   At release, moving sites 0, 1 and 2 hold the parity, zero and
   its complement. The moving region to the west is blank down
   to the selected cut. A moving coordinate i at time t refers to
   physical site i+t before the final translation.
3. For the **fixed** placement use moving cut −16A at tick 15A − E.
   A first high advances two moving sites west per tick through
   blank material. After 8A ticks the cut holds the parity.
4. Immediately west of the cut, prepare a Canal transmitter by
   [triangular inversion](../../../Rule30/CopperPlug.lean). Translate the
   observer to zero. Its contact is at site 738A + 31. The finite
   initial patch has a period-533 western exterior and a blank east.
   From initialization onward all updates are ordinary Rule 30.

On an even label the first report comes 72 + 129·18A ticks after
contact. On an odd label there is no report at any time. In a
separate diagnostic copy a single flip on the incoming signal at
**any** tick from release through contact reverses this all-time
verdict. At u ticks after release the tested site is 738A + 31 + 8A − u.

## Actual head and direct placement

Both placements have a literal parity bit at the real rank M+1
Binary tap when the second generated tape appears. The **direct**
variant locates that tap i by a bounded dyadic search in the
reference chain. It uses moving cut i and adds ceil(−i/2) ticks to
the fixed contact time. The signal's first passage there repeats
after two retained-strip periods of 4A each.

Changing the actual generated head prevents every parse with its
old head bit. On the direct placement it also flips the later
contact bit on that very moving ray. This intervention could disturb
the transmitter. The all-time reversal proof for a head-ray edit
applies at contact itself. The stronger whole-flight reversal above
uses the fixed placement's incoming signal.

## Independent replay

```sh
lake build Rule30.QueueVetoFrontResult
python3 -m unittest discover -s tests -p 'test_queue_veto_front.py'
g++ -std=c++17 -O3 -march=native native/queue_veto_front.cpp -o /tmp/queue-veto-front
python3 -m research queue_veto_front --full /tmp/queue-veto-front
```

The fast checks replay source commands, reconstruct the gate
layouts and exhaust the 262,144-tick retained periods of both
one-bit labels. The optional native check advances four closed
128-site moving strips through 17,179,869,184 ticks each. The
highest differing site at half period and the full return above
that site give the direct taps below.

| Label | 0 | 1 | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- | --- | --- |
| Tap | −22 | −28 | −50 | −39 | −53 | −49 |

The receiver check uses the actual direct suffix on a shortened
two-link return. For one-bit labels it also replays the fixed
flight and tests its actual incoming suffix. The first report on
the short return is at tick 330 on low, with a missed heartbeat
at 331. The high and vetoed runs are silent through tick 345.
The infinite quiet and full-length return claims come from Lean.
