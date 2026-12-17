# An old bit survives a stream and feeds later gates

Set site 7 to A. An independent stream of fresh bits can pass the
same nine-cell packet for as long as desired. At every block boundary
one physical site reads A and another reads the current bit B.
A gate then replaces A with any Boolean function of A and B.
Every later gate can reuse the result.

The packet moves west. The retained bit and the three input slots
occupy bounded space, regardless of how long the program runs.
This is an accumulator with a short queue. Unbounded writable storage,
a stationary return path and a cyclic tag halt alarm remain open.

## Run the circuit

```sh
make orbit_fast preload_fast
python3 -m research forward_loom_braid
python3 -m research forward_loom_braid --old 0
python3 -m research forward_loom_braid --flip
python3 -m unittest discover -s tests -p test_forward_loom_braid.py
lake build Rule30.ForwardLoomBraidChain
```

The first two runs have identical initial rows except at site 7.
The default stream is `011011001`. The first eight bits pass through
the packet before its ninth bit is used in a NAND. The answer passes
through XOR with 1 and then OR with 0.

| Tick | Register site | Pin site | A = 1 | A = 0 | Event |
|---|---|---|---|---|---|
| 8 | 2 | −6 | 1 | 0 | Read alongside 0 |
| 40 | −22 | −30 | 1 | 0 | Read alongside 1 |
| 264 | −190 | −198 | 1 | 0 | Read alongside 1 |
| 276 | −200 | −208 | 0 | 1 | NAND |
| 288 | −210 | −218 | 1 | 0 | XOR with 1 |
| 300 | −220 | −228 | 1 | 0 | OR with 0 |

The third run flips only site −198 just after sampling tick 264.
With A = 1 that changes the final result from 1 to 0. It is a causal
test of the younger input. Ordinary runs use no interventions.

## Two kinds of step

Read the local sites 8, 7, 2 and 0 as D, NOT G, H and B. The three
admissions are G, H and B in order from oldest to newest.
One eight-tick step moves the origin six sites west and uses a
14-cell western command 1180 + m. Integers are low bit first.

```text
D' = D XOR ((NOT G) AND H)
G' = H
H' = B
B' = B XOR m
```

The [cell proof](../../../Rule30/ForwardLoomBraidCell.lean) checks all 16
packets and both commands, allowing every eastern continuation.
[Installation](../../../Rule30/ForwardLoomBraidRun.lean) fixes the entire
western control before any data are selected. A desired pin sequence
takes the XOR of adjacent bits as masks. These masks are installed
in advance. Rule 30 alone updates the queue and the register.

Initially D = 0, G = NOT A, H = 1 and B = 0. One step puts A into D.
[Station.remember](../../../Rule30/ForwardLoomBraidHold.lean) proves that
changing the physical oldest slot in this kind of packet leaves all
future pins unchanged and complements D on **every** later step,
for arbitrary future masks. With unrestricted pins D also records
the parity of later rising edges.

To read A directly without knowing any of the intervening data,
send each free bit b as `b 0 b 0`. The two potential rises cancel.
For every stream s and every index k, [readout](../../../Rule30/ForwardLoomBraidChannel.lean)
proves the following exact sampling rule.

| Time | Register location | Register value | Input location | Input value |
|---|---|---|---|---|
| 32k + 8 | 2 − 24k | A | −6 − 24k | s[k] |

At this boundary H is zero. A [gate](../../../Rule30/ForwardLoomBraidLogic.lean)
takes 12 ticks and moves ten sites west. Its 22-cell command selects
opcode f and the next pin v. It writes bit `2*D+B` of f to the new D,
sets G to 1 and H to 0, and writes v to B. This returns a valid packet.
The [chain proof](../../../Rule30/ForwardLoomBraidChain.lean) covers every finite
list of later gates and the independent one-site pin test.
For example `--code 7:1,6:0,14:0` is the default three-gate program.

The finite replay uses blank tails, with an optional periodic right
tail in the tests. Infinite mask streams need an infinite installation.
[Periodicity](../../../Rule30/ForwardLoomBraidPeriod.lean) gives a common
eventually periodic west for all 16 initial states of a given eventually
periodic mask stream. Its period may depend on that stream. The reader
still chooses the sample tick and location.
