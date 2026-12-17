# A moving pilot recognizer with an input-independent schedule

For the pilot cyclic tag system `("10", "01", "")`, a mark means reaching a one at phase 2. The empty tape does not count. On **both original encodings**, a controller reading one physical cell at a time reports a mark exactly on the inputs that ever mark. It follows a prescribed path at speed zero or one to the right. Its script depends on the board and clock alone. It never receives a source state, the tape length, a launch address or the history of earlier launch times.

Two qualifications matter. The observer receives an unbounded external schedule of dates, addresses, mask bits and separators. Its report is produced by the observer. The pilot itself has a regular mark language, so this demonstration supplies neither universal computation nor a Cook halt word in Rule 30. For these exact phase encodings the common-language obstruction in [CookQueue](../../../Rule30/CookQueue.lean) still applies.

## Why three passes decide this pilot

Group all the symbols present at the start of a pass. Until a mark, each one appends a pair with one one, in position zero for phase 0 and position one for phase 1. Every zero appends nothing. Record each one's phase in order and the ending phase of the pass.

If that ending phase is `q` and the number of ones is `m`, the next ending phase is `q + 2m` modulo three. The phase of the zero-indexed `i`-th one increases by `q + 2i`. Three applications return the whole summary. Thus a mark ever occurs exactly when one occurs during the first three passes.

For length `n`, an original one at position `a` with `i` preceding ones visits the following phases up to the first mark, modulo three.

```
a
a + n + 2i
a + 2n + 4i + 2m
```

The controller maintains the prefix position and twice the number of preceding ones modulo three. On a one, it flags the hypothetical pairs `(n, 2m) mod 3` for which any of the three expressions is 2. At the end it looks up the actual pair. Once all nine pairs are flagged, one accepting sink suffices.

There are exactly **70 states** for deterministic one-pass recognition on the original binary alphabet with a decision at end of input. The checked tables include reachable prefixes and distinguishing continuations for all states. This lower bound makes no claim about other observation models.

## Removing all launch searches from the recognizer

Let `N` be the integer used to install the initial row. The clocks have spacing `P = 32` on Ring and `P = 524288` on pilot Queue. At a fixed moving ray `tap(k)`, a physical observation at tick `P s` equals the reference bit `A(N+s)`. For `H = 2^k`, the reference satisfies `A(s+H) = 1 XOR A(s)`.

The binary difference operator `D f(s) = f(s) XOR f(s+1)` satisfies `D^H f(s) = f(s) XOR f(s+H)`. Both `A` and the target bit `B(s) = bit k of s` have constant H-th difference one. Compute a mask of length `H+1` mapping all translates of A to B. First solve for the differences. Pad by a zero. If the value at zero is wrong, add the coefficients of `(1+z)^H` modulo two. This changes the answer at every shift without changing the first difference. The base case has constant output one. Calibration uses the reference alone.

Epoch `k` measures the parity selected by this mask at the following ordinary times and sites.

```
t = P (6H + i)       0 ≤ i ≤ H
x = t + tap(k)
```

The answer is bit `k` of the original `N` because six half-periods preserve it. No previous digit enters this calculation. After the last measurement the scanner holds its site for `tap(k) − tap(k+1)` ticks and then proceeds right to the next epoch at `12PH`. The hold is positive and shorter than `4PH`. The scanner may ignore unused epochs. There is room to release each result one tick after the last reading.

* Ring starts with site 15 at ticks zero and one, which distinguish zero, one and end of tape. For pending bit `b`, let `e,f` be the releases at addresses `4i+1,4i+2`. If `e=b`, the next bit is zero. Otherwise `f=b` indicates end. The remaining case gives one.
* Queue uses addresses `3i+1,3i+2`. The second bit indicates presence and the first gives the letter.

The work state has at most `70 × 3 × 2 × 2 = 840` values, storing the classifier, a pending letter or end, a saved bit and a parity bit. The physical row evolves with Rule 30 alone. The scanner's script and its finite control remain outside the row. It classifies the original input directly and does not identify a physical boundary at the time the source would mark.

For a marked input of length `n`, the **first report tick** is exact.

| Board | Tick |
| --- | ---: |
| Ring | `7 × 32 × 2^(4n−2) + 1` |
| Queue | `7 × 524288 × 2^(3n+2) + 1` |

Ring recognizes the unmarked empty tape at tick one.

## Lean and replay

All results use namespace `Rule30.Rotor.Front.Pair.Compass.Pilot`. Import [CompassPilotDirect](../../../Rule30/CompassPilotDirect.lean) for the complete chain.

| Result | Main theorem |
| --- | --- |
| First three passes | [three](../../../Rule30/CompassPilotReach.lean) |
| Exact table and lower bound | [correct](../../../Rule30/CompassPilotTable.lean), [minimal](../../../Rule30/CompassPilotMinimal.lean) |
| Arbitrary shifted anti-periodic traces | [solves, bit](../../../Rule30/CompassPilotSolve.lean) |
| Parity on a single physical cell at each sample date | [digit](../../../Rule30/CompassPilotSample.lean), [observed](../../../Rule30/CompassPilotParity.lean) |
| Rightward path | [stride, traversed, joins](../../../Rule30/CompassPilotPath.lean), [reachableRing](../../../Rule30/CompassPilotDates.lean) |
| Every original letter and end | [installedQ, atR](../../../Rule30/CompassPilotTape.lean) |
| Finite control on both installations | [onRing, onQueue](../../../Rule30/CompassPilotMachine.lean) |
| Earliest reports and exact mark equivalences | [firstRing, firstQueue, directRing, directQueue](../../../Rule30/CompassPilotDirect.lean) |

```sh
lake build Rule30.CompassPilotDirect
python3 -m unittest discover -s tests -p test_compass_pilot.py
python3 -m research compass_pilot ring '' 1 10 000 001
python3 -m research compass_pilot queue '' 1 10
```

Ring replay validates both the installed moving strip and all subsequent readings with independent exact light cones. The default strip covers rays −128 through 149 and continues the complete right period. Lower rays never influence the strip. On input `001`, the recognizer reports at tick 229377 after 1646 single-bit readings. The same schedule rejects `000`.

Queue replay uses exact cyclic temporal columns. Starting at the rightmost seed ray, it integrates each ray's toggles by binary prefix XOR, doubling the period for odd total parity and checking the complete cyclic Rule 30 equation. Its orbit emulator loads the installation phase, and the controller receives the measured bits. This compressed replay avoids materializing the entire patch. It reports on `10` at tick 939524097 after 444 readings. The optional `--backend columns` uses this method on Ring as well. These runs are finite checks. Memory and calibration time grow with the largest digit requested.
