# Reading a table with a computed address

A [period-29 count](CARRIER29_COUNTER.md) chooses which payload bit appears at a pair of stationary sites. The address survives an arbitrarily long table and can select a different bit from each subsequent table.

A prefix of m independent input bits uses ten identical count fields per bit. Let H be the number of ones. At ray `n = 2 + 7150m` the ordinary marker arrives at `t + 290H` where `t = 6 + 4880m`. The loader uses the length and individual literals only.

Every payload bit uses 1,008 rays. Both values transmit the marker in 718 ticks, so the difference is 290 ticks per entry. For entry j the marker arrives at `t + 718j + 290H`. Sample at age 43 relative to `t + 1008j`. This checks for an additional delay of exactly `290j`, which cancels the extra travelling distance and makes the two output sites stationary.

| Strobe | Physical sites in the given order | Result for payload b |
|---|---|---|
| j < H | t − n − 18, t − n − 19 | 00 |
| j = H | same | 10 for b = 1, 01 for b = 0 |
| j > H | same | unrestricted |

At the end of a table of length L, increase t by `718L` and n by `1008L`. This moves the next station 290L sites west. H is unchanged. A table shorter than H + 1 produces only zero strobes.

## Physical replay

```sh
python -m research.general.lamp_stop.carrier29_index 101 0010 1100 1100
python -m unittest tests.python.general.test_lamp_stop_carrier29_index
```

Here H is two. The first pair has its left site at −6,825 and strobes at ticks 14,689, 15,697 and 16,705. Its first three outputs are 00, 00, 10. The next two stations both return 00, 00, 01. The sampler prints later strobes too, but no claim is made about those. Every field on the original row depends only on its own input bit and position. Both exteriors are fixed, blank on the west and period 35 on the east.

The hardware supplies actual stationary values on this schedule. It does not store the selected bit in place of the count. [Rearming](CARRIER29_REARM.md) handles a separate route from the generated nonzero flag to a new delay.

## Kernel-checked details

* [Balanced fields](../../../Rule30/LampStopCarrier29Index.lean) and [pulse transmission](../../../Rule30/LampStopCarrier29IndexMove.lean)
* [All 16 selected Boolean taps and the stationary pair](../../../Rule30/LampStopCarrier29IndexStrobe.lean)
* [Independent loading](../../../Rule30/LampStopCarrier29IndexBoard.lean) and [selection at any table, including misses](../../../Rule30/LampStopCarrier29IndexRead.lean)
