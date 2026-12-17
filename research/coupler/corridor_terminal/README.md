# A live terminal for a growing Flare corridor

A low on a supplied moving ray can now release the clock. A high
on the same ray protects it forever. A **four-zero guard** on the
immediately following cells suffices for either answer, with no
restriction farther east. Every standard Queue lamp of rank j ≥ 3
has this guard at its sampling instant, including later copies.

Transfer from a general Bobbin computation remains conditional.
The lamp must actually arrive at the terminal, and its symbol
needs the appropriate logical meaning. This terminal tests a low
symbol or an empty tape. By itself it cannot tell them apart.

## Coordinates and timing

Start from the [growing corridor](../corridor/README.md) of depth
D > 0. Put T = 33D + 2, a = 286D + 64, and p = a + 24. The
[installation](../../../Rule30/CouplerCorridorSocket.lean) preserves all
of a supplied orbit on sites i ≥ p−T+t at every tick t. It fits
the low side with a fixed stencil, using earlier values on the
boundary rays. It requires no read of the terminal pin at T to
compute the stencil. The fitted strip can vary with the input.

The installed row at T has the following cells in increasing
physical order.

| Position | Contents |
| --- | --- |
| Below a | Periodic Flare region |
| a to a+16 | Non-opening profile 2, integer 47825 low bit first |
| a+17 to a+23 | 0110000 |
| p | Supplied bit |
| p+1 to p+4 | 0000 required of the supplied orbit |
| Above p+4 | Unrestricted |

For a low, a complete resting entrance is present at a−3 after
four more ticks. Its gate stays high on the first two visits.
The third, at T+35, has adjacent lows at a+6 and a+7. The first
lost high in column 2 occurs at **605D+171**. For a high, the
nine-bit permanent shield is established at a+20 by T+20. The
clock remains intact for all time. Flipping only p at T exchanges
the answers on a separate diagnostic evolution.

The [window check](../../../Rule30/CouplerCorridorTest.lean) starts with 32
sites and allows a fresh eastern neighbor at every step before
clipping to the final light cone. [Lean checks the two branches](../../../Rule30/CouplerCorridorCheck.lean)
in the kernel, then [lifts them to the physical clock](../../../Rule30/CouplerCorridorOutcome.lean).
The earlier growing entrances and the first defect at 43 or 51
remain valid.

## What an incoming lamp supplies

For the [ordinary Queue](../../compass_queue/overview/README.md) at a launch of tape w
and address j, the [lamp](../../../Rule30/CouplerCorridorLamp.lean) is at
tap(j+1) after skip(j,false) strobes. Every 2^(j+2) strobes after
that the same bit occurs there again in moving coordinates. The
bit is high exactly on a high head. At every such reading the
moving cells to the east through the site before the Queue source
are zero, giving the guard for j ≥ 3. If these five cells coincide
with p through p+4 at T, all timing, shield and diagnostic
conclusions apply. A preparer still has to achieve this incidence.

## Ordinary witnesses and replay

The [one-ray examples](../../../Rule30/CouplerCorridorPin.lean) work at
every positive depth. Their delivery rows differ only at p.
Earlier rows can differ throughout the fitted strip. A second
finite test uses supplied upper words 0110110110 and 0110110111
with blank east. Both data rays start low. At D = 1 the data
bits are respectively low and high at tick 35, site 374. The
first orbit loses a high at tick 776. The other remains quiet.

```sh
lake build Rule30.CouplerCorridorLamp
python -m research coupler_corridor_terminal 1 0110110111
python -m research coupler_corridor_terminal 9 0
python -m unittest discover -s tests -p test_coupler_corridor_terminal.py
```

The raw replay checks through 99 ticks beyond the expected loss
and separately toggles the data cell at delivery. Infinite
silence follows from the guard and shield proofs.
