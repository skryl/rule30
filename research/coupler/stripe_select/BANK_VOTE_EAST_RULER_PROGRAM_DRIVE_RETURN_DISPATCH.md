# Two reads of the same program under opposite physical selectors

The [previous controller](BANK_VOTE_EAST_RULER_PROGRAM_DRIVE_RETURN_SELECTOR.md)
has a moving register bank. Here a computed register value can be the
argument to two successive table reads. The same two tables are read
again on the same orbit with the opposite argument. Each table can be
any of the four unary Boolean functions, including constants.

A ray `i` at tick `t` means physical site `i+t` of the ordinary Rule 30
orbit. All finite initial rows below have fixed zero exteriors. Every
quoted output is a physical bit. An external reader still identifies
the outputs and their dates. There is no physical halt test.

## A 45-site program

[Dual.program and Dual.pairs](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualPair.lean)
use the interval −44 through 0. For any two functions `u,v` there
is a single initial word. On every period starting at `P=1048576m`
the following two launches use that word.

| Launch tick t | Ray −38 at t | Ray −41 at t+3 | Ray −44 at completion |
| --- | --- | --- | --- |
| P+988 | 1 | u(1) | v(u(1)) |
| P+9180 | 0 | u(0) | v(u(0)) |

Here the value at −41 is the actual next input. Both launches decode
the same two complete tables from their respective operands. Neither
the bit at −38 nor the bit at −41 is supplied as a fresh input.
`Visit.physical` gives the sites and `Visit.next` feeds the answer to
a third instruction. The completion delay is 5 to 7 ticks in the
native enumeration, with exact fixed dates below for a subfamily.

[Dual.literal](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualLiteral.lean)
gives one base word, `0x10000ef41064` in increasing-site order
starting with the least significant bit at −44. Add `8i+2a+b`.
Only the three initial sites −41, −43, −44 vary, with bits `i,a,b`.
For the launch with selector `s`, define `T=P+993` if `s=1` and
`T=P+9186` if `s=0`. Then [Dual.selected and Dual.switches](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualTiming.lean)
give

```
run x T (T−44) = ¬b XOR ((s = i) AND (a XOR i)).
```

Flipping the literal `a` toggles precisely the visit named by `i`.
Flipping `b` toggles both. All eight settings share both output dates.
No adjustment to later inputs is required for these two reads.

[Dual.interval, Dual.both and Dual.repeated](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualTape.lean)
attach another arbitrary list of n unary tables in 3n further sites.
Both original visits retain their timing and outputs. Both answers feed
the extension. Choose either visit at installation time to calibrate
the extension. For that visit the specified tables recur together every
`1048576 × 4^n` ticks. The other visit uses the current contents of the
extension, which need not be those same n tables.

## How the transfer works

The [relay](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayTable.lean)
requires a permanent high ray j to the east with `i+1<j`.
At each launch, the four consecutive rays `i,i−1,i−2,i−3`
carry `s,a,b,d`. Wait for the first low at `i+1`, at most
`j−i−1` ticks. Each tick while that guard is high replaces
the four values simultaneously by

```
¬s, ¬a, b XOR (s OR a), d XOR (a OR b).
```

Once the guard opens, the output at ray `i−3` two ticks later
is `d XOR (s AND (a = b))` in the opening values. It is the raw
input for the next transfer at `i−3`. This describes any number of
transfers without changing the orbit. For fixed wait and launch
bit `a`, the two *launch* bits `b,d` bijectively encode the two
possible outputs for `s=0,1`. In particular `decode` does not use s.

[Relay.compile and Relay.independent](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayCompile.lean)
select the two initial sites per entry in order, leaving the third
untouched. Earlier reads are preserved. With the machine below,
the first n transfers starting at tick 988 finish by
`988+n(40+3n)`. [Relay.repeats](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayPeriod.lean)
gives a common return interval `65536 × 4^n`.
The initializer evaluates partial trajectories to align the operand
bits with their launch times. This dependence on previous evolution
precludes inferring an efficient complexity reduction from the flight
time or footprint alone.

## Evolving operands and address

[Machine.program](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMachineCycle.lean)
uses five independently loadable registers `g,z,U,V,W` at rays
−34 through −38. At tick `8192m` denote the current contents by
these letters. Offsets from that tick include the following.

| Offset | Ray | Physical value |
| --- | --- | --- |
| 1 | −35 | k = z XOR g |
| 194 | −37 | T = V XOR (g AND U) |
| 278 | −38 | W XOR (if g AND z then U else V) |
| 652 | −36, −37 | U XOR k, V XOR ¬k |
| 988 | −38 | W XOR (if k then U else V) |

At the next visit the five registers contain
`¬g, k, U XOR k, V XOR ¬(k XOR (¬g AND U)), W XOR ¬(¬z AND T)`.
Every control pair occurs within four visits. After two visits k
complements. After four visits V complements and W changes by
`¬g OR z`. After eight the five registers return. This mechanism
has finite period. Its raw read at +988 starts the relay.

## Independent high-rank operations

A separate [Burst.program](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstProgram.lean)
shares the evolving machine with any finite number of ten-bit
blocks placed at ranks `141+139i` of the growing hierarchy.
The rank-k pulse interval is `64 × 2^k`. Blocks use current
operands at every launch. Every 1024th launch of a block also
restores its initial literal requests.

In descending ray order name the ten inputs `c,A,B,D,E,F,H,I,J,K`.
Let `p=c AND (A=B)`. At offsets 2, 4, 8, 16 respectively,
D, E, H, I appear toggled by p. With D′ and E′ measured at
offsets 2 and 4, the toggle of K at offset 32 is

```
p AND (F = (A AND ¬(D′ AND E′))).
```

This answer participates in the next western update at offset 33.
[Burst.operate](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstGate.lean)
restores all ten at offset 64. The transient operations do not
constitute permanent writes to independent deeper ranks.
[Burst.cost](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstCost.lean)
bounds the full succinct encoding including origin and all counts by
`354+278n+n(333+278n)` for n blocks. Marker search, the expanded
row and the pulse intervals can be exponential. This is a bound on
description size only.

## Checks and limits

Run the [dispatch checks](coupler_stripe_select_bank_vote_east_ruler_program_drive_return_dispatch.py) with the native orbit runner built.
Use either `avx512` or `avx2` where supported.

```sh
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive_return_dispatch --backend avx512
python3 -m unittest tests/python/coupler/test_coupler_stripe_select_bank_vote_east_ruler_program_drive_return_dispatch.py
```

The two backends cover all 32 machine starts, all 1024 local ten-bit
patterns, a 16-entry calibrated prefix, all 64 candidate masks for
the paired controller, two full periods of the selected 16 pairs
and eight further commands after both choices of launch on each
three-pin board. Of the 64 masks, 26 reuse both tables and together
cover all 16 ordered pairs. The high-rank recurrences rely on the
Lean arguments, without direct simulation out to those dates.

The relay can continue indefinitely on one orbit. Its freely requested
program is finite. Reusing arbitrary longer programs on changing
selectors without trajectory calibration remains open. None of these
results proves L-hardness, unbounded programmable memory or universality.
