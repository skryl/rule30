# A two-tick controller on a growing word

The [seven-site relay](PrimeSwitchScanEndless.md) does more than
pass a bit along its first chain. Both seeds also run a controller
every two ticks. One choice of the pin increments a two-bit register.
The other holds that register at three. The low bit computed on each
cycle selects one of two reversible updates of the remaining word.

## The operation

Use the [two-bit scan](PrimeSwitchScan.md) with constant inlet
`(c,0)`. Its initial word consists of two control cells and a tail
`w` of pairs.

```
(0,1)  (0,L)  (H,D)  (X,Y)  …
               └── w ───────…
```

Two sweeps restore the control cells in the same format, with the
new low bit `B = L XOR c`. The first sweep reaches the tail with
port `(NOT B,1)`. The second reaches it with `(B,0)`. Together they
change the first pair of the tail by

```
H' = H XOR (NOT B)
D' = D XOR (NOT H)
```

The new selector `H'` determines whether `D'` changes on the following
cycle. Each input pair can be chosen independently. Changing the new
low bit always changes the new selector with the same old tail.
Each choice acts reversibly on the whole word and preserves exactly
which prefixes agree. [Cycle.restore, run, distinct, nextRead and
count](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanCycle.lean)
prove these statements for every cycle. For `c = 1` the number
`L + 2H` increases by one modulo four.

## Simultaneous physical readout

At tick `t = 2k`, sample sites `t−5`, `t−6` and `t−7` as `a,b,d`.
The digits at cycle `k` are `L = NOT a`, `H = a XOR b` and
`D = NOT d`. [Cycle.read and installed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanReadout.lean)
prove the readout and the physical evolution of every finite
installation with an arbitrary western exterior. Only the data and
initial pin are supplied. No site is intervened on after tick zero.

## Growth on the same orbit

For the seeds `110110c` at sites −7 through −1 and zeros elsewhere,
the initial state has `L = H = 1`, `D = 0`. The tail begins
`(1,0),(0,1),(1,0),(0,1),…`. [Seven.atCycle, counting, holding,
growing and deep](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanSevenCycle.lean)
prove the cycle law on that entire infinite tail. They also prove
that the last occupied pair in the simultaneous word at tick `t`
has index `2+t`, counted from zero. Every later pair is blank.

The moving edge copies one fixed pair on every tick.
[Edge.next and Edge.forever](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanGrowth.lean)
explain why this growth persists. Every finite prefix recurs even as
all full rows of the simultaneous word remain distinct. Growth does
not supply independent inputs at the edge. The one-way prefix law
still prevents deeper writes from steering this fixed controller.
Universality would need a way to use growing data in later decisions
beyond this finite register.

## Replay

The [tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_scan_cycle.py)
compare all 64 choices of pin, low bit and two free pairs with raw
Rule 30 rows at 17 cycle boundaries. They check the seven-site seeds
for 4,096 cycles and the edge at every tick, or 48 cycles with the
Python fallback.

```sh
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_scan_cycle
lake build Rule30.BobbinLogicTailPrimeEpochSwitchScanSevenCycle
```
