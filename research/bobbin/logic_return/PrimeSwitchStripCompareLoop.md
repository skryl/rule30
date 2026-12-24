# A comparison followed by a returning timer operation

Use the [two-position comparison](PrimeSwitchStripCompare.md) with
`S=1`. When one timer first reaches zero, the remaining count can
be arbitrarily large. Two bits of one cell now distinguish **continue
east, continue west or finish**. A physical multiplexer writes one
of the tests or the independent data bit. The continuing cases
restore the input format, including the data bit and the expanded
payload, at the next visit.

## What a visit does

Start at reference site 0 at tick 0. At each visit read site
`reference + 4` after three ticks and again after four. Call these
bits `P,Q`. They test whether the remaining counts are positive.
At offsets 9 and 10 the row writes the following pairs.

| P Q | After 8 ticks | After 9 ticks | Next visit | Payload growth |
|---|---|---|---|---|
| 1 1 | 0 1 | 1 1 | Same site after 48 ticks | 72 |
| 0 1 | 1 1 | 0 0 | 16 east after 16 ticks | 24 |
| 1 0 | 1 D | D !D | 16 west after 32 ticks | 48 |
| 0 0 | 0 D | D D | Finish | — |

At tick eight, the two cells are `P XOR Q` and `Q OR D`. At tick
nine, the first cell is **P if Q, else D**. The second is
`P if Q, else D XOR P`. All eight combinations of `P,Q,D` are
possible. [Loop.tests and reduced](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareLoop.lean)
and [Loop.words and outputs](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripComparePorts.lean)
prove the tests, restoration and writes for every payload.

When both timers are positive they decrease together. Their first
comparison occurs at the original reference point with
`P = (b < a)` and `Q = (a < b)`. That very `Q` selects between clearing
the first output and writing `D`. If the counts differ, the visits
now move through the residual count until it reaches zero.

## A result used again

For an eastward continuation, `Q` at offset 4 and tick 4, the selected
write at offset 9 and tick 9, and the next visit's test at offset 20
and tick 20 lie on one right-moving light ray. Rule 30 XORs the
left input with an expression using the two cells farther east.
A difference on this ray leaves every cell to its east unchanged
and toggles every subsequent value on the ray.

[Loop.carry, cascade and eastward](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareFeedback.lean)
prove the physical dependence. Run the same initial row with just
the sender pin changed to `S=0`. Compare both orbits at the locations
chosen by the first. The three bits above all change, while the
adjacent second output stays the same. This holds on every eastward
return, including the last one before zero. There is no edit during
either execution. The alternate row need not have the same walk.

## What returns and what remains open

After `k` visits let `u = min(a,k)` and `r = min(b,k)`. The next
reference point is at `16(r−u)`, at tick `32u + 16r`. The word from
the surviving western signal onward is the original format with
counts `a−u,b−r`, unchanged `D` and a payload longer by `48u + 24r`
sites. For fixed pins and counts this payload still distinguishes
any two initial words of the same length.

[Loop.physical, survives, exit and final](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareDrive.lean)
prove the walk reaches both zeros after exactly `max(a,b)` moves.
[Loop.branch, returns, payload and memory](../../../Rule30/BobbinLogicTailPrimeEpochSwitchStripCompareReturn.lean)
give the first comparison, repeated representation and growing word.

The walk describes where to read an ordinary orbit. Its change of
reference position is a reader operation. The physical nonzero tests
and data writes take place independently of the reader. Only the
walk ends at both zeros. Rule 30 continues. The two timers both count
down, and their initial separation sets the final collision time.
No new timer is loaded from the resulting payload.

## Independent replay

```sh
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_strip_compare_loop 40 57
```

[The replay](bobbin_logic_return_tail_prime_epoch_switch_strip_compare_loop.py)
uses only the two observed bits to locate successive visits. It then
checks the full surviving interval and both output pairs against
separate word calculations. [Tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_strip_compare_loop.py)
cover all eight initial states and long returns in both directions.

In AVX-512 replay both `40,57` and `57,40` reached their comparison
at tick 1,920. The eastward case reached both zeros 17 moves later
at site 272 and tick 2,192. The westward case arrived at site −272
and tick 2,464. The surviving storage lengths were 3,295 and 3,703.
