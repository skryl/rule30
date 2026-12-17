# A bit moving to the right at speed 1/10

`Rule30.RightMemory.robust` proves an indefinite, positive-speed transmission
under the ordinary Rule 30 update. Put the following material relative to
position zero, or translate the entire construction.

* At positions −1, −2, … repeat the 101 bits below in the printed order.
* Put 1 at site 0.
* At sites 1 through 13 put the low-to-high bits of 4521 for data bit 1
  or 4525 for data bit 0. Only site 3 changes, and it holds the complement
  of the bit.
* Every position from 14 on is unconstrained, independently for each bit.

```
10001101100111100010110010111010000110011011110000101001011110101101001010100011101010111001101010011
```

For every natural k, site k+1 at tick 10k+2 contains the data bit.
`RightMemory.transmits` packages this in an `Encoding` with a zero right
tail, taking the first input bit and using false for an empty word.

## How it repeats

At tick 10k take k as the new origin. The left material through site 0
has returned in these coordinates. The needed right prefix is exactly 4521
on 13 bits for the true state. For false, only the first four bits matter
and their value may be 3, 5 or 13. `RightMemory.ready` makes this invariant
explicit. The two adjacent sites give the following traces from tick 10k
through tick 10k+9.

| Site relative to k | Data 0 | Data 1 |
|---|---|---|
| 0 | 1011111110 | 1011111110 |
| 1 | 1000000000 | 1010101000 |

Whenever the two responses at site 1 differ, site 0 is high. Its local
OR therefore stays the same across both executions. The left controller
comes from solving the Rule 30 equation for its left input. The last
time in each ten-bit column wraps to time zero one column farther left,
accounting for the positive displacement. The resulting pairs of columns
repeat after 101 sites, beginning at site −1.

The finite check uses 17-bit prefix masks. It allows a fresh unknown bit
at the right edge on each individual tick, proves the traces above, and
forces the next origin to be high. Dropping that first bit gives the
initial invariant again. The proof gives no rigid shape to the right of
the register and makes no promise about the states of a detector before
arrival. A device that needs the data to turn around or move farther
left must supply another interaction.

`python3 -m research right_memory --cycles 1000` checks the prefix implication
independently by forward enumeration and runs random-exterior examples.
