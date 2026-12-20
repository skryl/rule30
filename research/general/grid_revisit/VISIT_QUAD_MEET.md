# Two pulse counts meet at a physical AND gate

Choose any nonnegative integers h and j independently. Load a finite patch between the same two periodic backgrounds as the [toggle](VISIT_QUAD_TOGGLE.md). Every 96 ticks one count falls by one and the other rises by one. Three adjacent cells physically present the running flag and two copies of the inverted parity of the rising count. The next Rule 30 tick computes their conjunction with the parity restored.

At turn k, for 0 ≤ k ≤ h, the gate reads

```
active = [k < h]
parity = (j + k) mod 2
output = active AND parity
```

The output is a single raw cell on a moving ray. No external parity or pulse-count computation is used to form it. An observer still needs to know the cut and phase to read it. No claim is made about that output after k = h. The rising count continues forever.

## Replay

Run from the repository root.

```sh
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet 5 2
python -m research.general.grid_revisit.grid_revisit_visit_quad_meet 5 2 --flip-at 2
python -m unittest discover -s tests/python/general -p test_grid_revisit_visit_quad_meet.py
```

The first run uses the ordinary orbit. The second run flips one of its cells at turn 2 as a causal check. Both runs have identical countdown and rising pulse histories.

| Turn | Remaining | Rising count | Active | Parity | Output | Output after flip at turn 2 |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 5 | 2 | 1 | 0 | 0 | 0 |
| 1 | 4 | 3 | 1 | 1 | 1 | 1 |
| 2 | 3 | 4 | 1 | 0 | 0 | 1 |
| 3 | 2 | 5 | 1 | 1 | 1 | 0 |
| 4 | 1 | 6 | 1 | 0 | 0 | 1 |
| 5 | 0 | 7 | 0 | 1 | 0 | 0 |

The sampled rising count then reaches 8, 9 and 10. The runner checks every trit through the terminator on both cuts. The AND output is sampled directly. The tests also change the raw running flag one tick before the AND and compare a short AVX run against the Python reference.

## Encoding and dynamics

Ray r at tick t means physical site t−r. A trit at cut r is 2 if ray r−1 is high and otherwise equals the bit at ray r−2. Let Q be `200212201220`, M0 be `20020201222` and F be `20020201222121222012201220`. F begins with M0 and specifies fifteen more trits.

Use the toggle row with the low initial bit. A turn of this row is 96 ticks. To build the finite patch, take the following two prefixes of that row in moving coordinates, in order of increasing ray.

1. Take w = 36 + 152·8·(⌊h/9⌋+1) rays starting at ray 0 after 9−(h mod 9) turns.
2. Take 36+152j rays starting at ray 0 after j turns.

Continue with the same 152-cell gain material to the west and 20-cell clock to the east. The total patch length is always congruent to 72 modulo 152. Thus both exterior phases are common across inputs.

The initial prefix is chosen by pulse arithmetic. Each gain word contributes exactly nine Q pulses and then passes on F, starting from the low toggle's initial 26-trit history. The cut w consequently sees exactly 8h Q pulses followed by F. Its incoming history depends only on cells strictly east of the cut. The second prefix cannot disturb the first one.

While the first count runs, every group of eight Q pulses advances **the entire suffix** of the second prefix as though it had its own Q drive. Its low bit is the toggle at ray w+29. The output for each turn, including the terminal turn, follows from these sites.

| Offset from 96k | Ray | Bit or trit history |
| --- | --- | --- |
| 0 | w | Q repeated 8(h−k) times, then F |
| 0 | w+36+152(j+k) | Q repeated j+k times, then M0 |
| 0 | w+29 | b = parity of j+k |
| 39 | w+28 | a = running flag |
| 39 | w+29 and w+30 | both equal NOT b |
| 40 | w+30 | (NOT b) XOR ((NOT b) OR a) = a AND b |

The rightmost gate equation is the local Rule 30 update in moving coordinates. A one-cell intervention on the generated flag replaces a by the assigned value. An earlier change to ray w+29 at turn k with j+k positive selects the toggle phase at every turn through h. The outer train lies beyond that change's light cone through its complete marker. The induction preserving the outer train applies at every later turn.

## Lean map

The modules below use prefix `GridRevisitVisitQuadPulseBeat`. The general cone bound lives in `GridRevisitVisitQuadPulseGate`.

| Suffix | Result |
| --- | --- |
| Nest | Generic prefix splice and preservation of the independently loaded rising count |
| Meet, MeetGain | Propagation of the 26-trit terminator and exactly nine pulses per gain word |
| MeetContact | Three-cell encounter, next-tick AND, and intervention on the live running flag |
| MeetRemain | Exact countdown and arbitrary western continuation under all preceding clock turns |
| MeetBoard | Input loader, both counts, common exteriors and ordinary-orbit gate |
| MeetLinked | Repeated operation, persistent one-cell phase change and unconditional later growth |

The independent initial values and physical gate permit an unbounded family of run lengths. A [separate receiver](VISIT_QUAD_MEET_NAND.md) now uses the generated AND cell to launch a finite NAND program. Repeated unbounded selection, a fixed halt detector and a proof of universality remain open for this construction.
