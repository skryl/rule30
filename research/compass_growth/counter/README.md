# Five two-counter instructions on one growing Rule 30 orbit

[CompassGrowthCounterLoop.lean](../../../Rule30/CompassGrowthCounterLoop.lean)
proves a fixed two-counter machine with separate, positive times for
every DECJZ and every INC. All five entry labels accept arbitrary
independent natural X and Y. On the single seed for `testX(0,0)`,
both DECJZ labels and both ordinary INC labels visit **every pair of
natural register values**. The extra INC visits every (X,0).

The program uses the shared [Two.step](../../../Rule30/TwoMachine.lean)
semantics. A successful test decrements only its operand. Its
receiver increments at the following instruction.

| Label | Instruction | Nonzero exit | Zero exit |
|---|---|---|---|
| testX | DECJZ X | putY | testY |
| putY | INC Y, go to testX | | |
| testY | DECJZ Y | putX | grow |
| putX | INC X, go to testY | | |
| grow | INC X, go to testX | | |

The program transfers X into Y, then Y into X, increments X once,
and repeats. It never halts. This supplies a specific finite control
table with fresh zero tests on unbounded registers. It leaves arbitrary
control tables, general jumps and fixed-site halt detection open.

## Physical representation

Use the [growing transfer](../overview/README.md) train from a single 1.
In ray coordinates a site at tick t and ray r is physical site t+r.
The initial mass n is X+Y plus one if the initial instruction is an
INC. The rightmost 1 is translated to ray n.

Let D(i) be the nearest distance below the source at reference time
2^i. Take the first i ≥ 5 with floor((D(i)−3)/2) ≥ 2n. At level j
define

* Pⱼ = 2^(i+4j) and rⱼ = n−D(i+4j).
* The auxiliary ray is n−D(i+4j+1).
* Fⱼ = floor((D(i+4j)−1)/2) and Sⱼ = Fⱼ−2(n+j).

Four strictly increasing distances guarantee Fⱼ₊₁ ≥ Fⱼ+2, so the
starting ages Sⱼ stay positive. The new transfer has room for one
more register unit each round.

At age s, a marker begins at n−2s. The live sender contains
floor((Fⱼ−s)/2) and the receiver floor((s−Sⱼ)/2). At even offset
s−Sⱼ the PC is DECJZ. At odd offset it is the receiving INC. One
tick from an even offset reduces the sender by one. The next tick
increments the receiver. The active tap flag at rⱼ+2 rises at age
Fⱼ, exactly the zero case at a test.

| Reference time | Ages | Active tap | Instruction |
|---|---|---|---|
| 31Pⱼ+s | Sⱼ…Fⱼ | j | testX and putY |
| 32Pⱼ+s | Sⱼ…Fⱼ | j | testY and putX |
| 32Pⱼ+Fⱼ₊₁ | Fⱼ₊₁ | j+1 | grow |

The last time is also 2Pⱼ₊₁+Fⱼ₊₁. The same Y-zero marker travels
to the lower tap and writes the bit that the next X leg consumes.
The read at the lower tap represents (grow,n+j,0). The next X
entry represents (testX,n+j+1,0).

## Starting anywhere

The compiler installs the whole finite moving row at the following
reference time T, with blank tails on both sides. No further source
instructions or orbit samples are compiled into the patch.

| Initial label | T |
|---|---|
| testX | 31P₀+S₀+2Y |
| putY | 31P₀+S₀+2Y+1 |
| testY | 32P₀+S₀+2X |
| putX | 32P₀+S₀+2X+1 |
| grow | 2P₀+S₀+2Y |

The special grow entry allows nonzero Y. It waits 29P₀ ticks and
enters testX with exactly (X+1,Y). A three-bit low-first label in
table order precedes the low-first binary pair in `Growth.input`.
The finite patch occupies [n−2T,n].

## What controls a step

The live observer `Track.follow` retains only the current tap index,
with the fixed initial layout. Let b and u be the active and
auxiliary bits and let w be the bit Rule 30 writes at the active tap
one tick later. Then b XOR w is the zero flag. At testX, w=1 selects
putY and w=0 selects testY. At testY, w=1 selects grow and w=0
selects putX. The three old bits at the active ray, auxiliary ray
and n−1 determine the current label, including the extra INC.
The last bit alternates every tick and is calibrated by Fⱼ mod 2.

| Condition | Delay | Next tap |
|---|---|---|
| b=1, w=0 | Pⱼ+Sⱼ−Fⱼ | j |
| b=0, u=0, w=1 | Fⱼ₊₁−Fⱼ | j+1 |
| b=0, u=1, w=1 | 29Pⱼ+Sⱼ−Fⱼ | j |
| b=0, u=1, w=0 | 29Pⱼ | j |
| otherwise | 1 | j |

The observer uses these raw sites to time observations. It does not
write the tape. The registers can be recovered from the first 1
above the active ray. A second reader takes a single moving snapshot
and a precision w ≥ i+4j+6. It recovers n, the reference phase,
the current label and both registers within radius D(w−1), without
a clock or tap index. The radius and waiting times grow. The
construction has no bounded-size local controller for scheduling.

## Causal checks

* At either positive DECJZ, raising the flag alone flips the actual
  Rule 30 write and selects the other successor label.
* Erasing both copies of the Y-zero marker cancels the growth tap
  write. On the ordinary orbit that same written bit is present at
  the next X entry.
* Flip just the completed X-zero write. The next leg then starts
  at (testX,N,0) instead of (testY,0,N), where N=n+j. Through its
  next zero test the identical live observer reads every one of
  the opposite transfer's DECJZ and INC instructions. This edit
  redirects a whole leg. It changes the decoded direction and the
  assignment of the balances, and carries no guarantee after that
  leg.

## Checks and theorem map

```sh
lake build Rule30.CompassGrowthCounterLoop
python3 -m unittest discover -s tests -p test_compass_growth_counter.py
python3 -m research compass_growth_counter 2 1
python3 -m research compass_growth_counter 1 1 --redirect 0
python3 -m research compass_growth_counter 0 0 --rounds 3
```

The last example benefits from `make orbit_fast`. It checks 22
instructions through tick 4,062,251. For (2,1) the first testX
zero occurs at tick 4. The testY zero at tick 68 feeds grow at
74 and the next testX at 29,762. For (1,1) flipping physical site
−10 at tick 3 reverses the leg beginning at tick 62. The Python
replay samples one uninterrupted orbit and compares each live
observation with both the snapshot decoder and the independent
source transition table.

All names below are relative to
`Rule30.Rotor.Front.Pair.Compass.Growth.Counter`.

| Theorems | Claim |
|---|---|
| `Track.instruction`, `Track.trajectory` | One ordinary source instruction per visit |
| `installed`, `prepare`, `loop` | All input configurations and all step counts |
| `decoded`, `Track.readout`, `label_read` | Snapshot, live marker and three-bit label readers |
| `monitor`, `signal` | Iterated observer and physical zero decisions |
| `Track.force`, `Track.feed`, `Track.redirect` | Control interventions |
| `enumerates` | One orbit visits every allowed label and pair |
