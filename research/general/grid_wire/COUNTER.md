# A single-bit detector and a traveling counter

This second family uses the [five-cell clock](../grid_delay/FIVE.md). The five fixed high cells occupy sites $-1$ through $3$, and all other cells east of $-30$ are initially low. The clock runs while a tape is moving through the western sites.

## A fixed bit for any tape depth

A station $j$ is at site $s_j=-31-2j$. Write a literal digit $w_j$ at $s_j$ and put a high spacer at $s_j+1$. The tape can be finite with zero padding, or it can extend indefinitely. No clock activity can alter an alternating clear interval from its high eastern boundary.

If the first high digit is $w_n$, the first high at $s_0=-31$ occurs exactly at tick $2n$. It passes station $j$ at tick $2(n-j)$ for every $0\leq j\leq n$. Replacing just the passing bit at that station by $q$ makes the detector at tick $2n$ read $q$. With an all-zero tape there is never a high. The fixed raw bit therefore detects the presence of a high digit at any depth without counting or setting a time horizon.

The [spacing argument](../../../Rule30/GridWireBase.lean) protects the empty interval. [Wire.detects and Wire.relay](../../../Rule30/GridWireSignal.lean) give the detector and sensitivity claims.

## Transmitting an entire word

Put a marker at $s_n$ after $n$ clear stations, followed on the west by $m$ more literal digits at the same two-cell spacing. When $4^m$ divides $n$, the marker, all $m$ digits and their spacers arrive intact at stations 0 through $m$ at tick $2n$. There is no upper bound on the distance. The divisibility requirement depends on the payload width.

The proof compares the row through the arrival time to a row whose alternating pattern extends indefinitely to the east. In the moving frame the marker ray returns after two ticks there. Each further ray costs at most one period doubling. The two evolutions agree on the whole received interval until the marker passes. [Wire.transport and Wire.lands](../../../Rule30/GridWireRestoration.lean) state the result for every receiving station.

## A counter that changes during the trip

For $n$ updates, leave $2n$ clear stations, then place a register at $r=-31-4n$. At sites $r,r-1,\ldots,r-5$ put

$$
(1,1,b,1,c,d).
$$

The last bit $d$ is independently writable. In this variant every cell farther west may be arbitrary. In four ticks the register advances four cells east and its data change to

$$
(b',c',d')=(\neg b,\ c\oplus\neg b,\ d\oplus(b\land c)).
$$

The number $((1+b+2c)\bmod4)+4d$ decreases by one modulo eight. Every step uses the newly generated digits. For example, replacing only the low bit at any intermediate stage changes the next middle bit and controls the possible change in the high bit. The first high at $-31$ announces arrival after $n$ decrements, and the data are then at $-33,-35,-36$.

The number of decrements has no upper bound. The register has eight states. Its duration is set by a clear gap that is already present in the initial row. [Count.advance](../../../Rule30/GridWireCount.lean) handles every intermediate step and [Count.reports and Count.control](../../../Rule30/GridWireStart.lean) give the first-event listener and one-bit test.

The arbitrary trailing tape continues through the same fixed site. Its digit $j$ first contributes at tick $4n+6+j$. [Head.fresh and Head.chosen](../../../Rule30/GridWireFresh.lean) give the data and selector sensitivity for this installation. The [period-seven family](README.md) additionally couples the fixed site to a Peres gate and proves repeated recovery of every finite tape prefix.
