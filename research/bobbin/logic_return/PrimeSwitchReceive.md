# A computed parity chooses the next arithmetic write

[West.received](../../../Rule30/BobbinLogicTailPrimeEpochSwitchReceive.lean)
uses two overlapping [arithmetic views](PrimeSwitchOperand.md) of
one register. Fix a width $m$ and a lower raw digit $a<m$. Set
$P=2^m$. Every block of $2P$ samples contains the following operations.

| Sample in the block | Operation |
|---|---|
| 0 | The higher natural starts the block at $Y$. |
| $P$ | The lower natural has gained one. Its signed parity is now at digit $m$. All raw digits below $m$ have returned. |
| $P+1$ | The higher natural has changed or held according to a signed AND of the returned digit $a$ and the new parity at $m$. |
| $2P$ | The next block starts at $Y+1$. |

The two input bits and every positive initial $Y$ can be chosen
independently. The other lower raw settings are common. The higher
value can change during the first $P$ samples, so its update is
relative to its value **at sample $P$**.
[Split.offset](../../../Rule30/BobbinLogicTailPrimeEpochSwitchPass.lean)
proves that increasing the high input by $j$ adds exactly $j$ to its
entire trajectory. The sequence of operations remains unchanged.

## Two placements

[Fixed.fixed](../../../Rule30/BobbinLogicTailPrimeEpochSwitchSuffix.lean)
keeps all [read rays](../../../Rule30/BobbinLogicTailPrimeEpochSwitchFixed.lean)
fixed relative to the east header. At a chosen rank and initial
controller, every load uses the same sampling times and sites. Every
initial site starting at the target can instead contain arbitrary data.
The same conditional raw toggles still occur forever, and
[Fixed.retained_suffix](../../../Rule30/BobbinLogicTailPrimeEpochSwitchSuffix.lean)
preserves every distinction between suffixes at every tick. This
is information retention. A general replacement suffix need not
have the arithmetic interpretation of a compiled high input.

The [west placement](PrimeSwitchZero.md) translates the patch so
a bounded zero event has a fixed moving detector. The arithmetic
read sites then translate with the input. The fixed east rays and
the fixed west certificate are properties of different placements.

## Native example

For $m=3$ at rank zero, let $a$ be the digit at payload index 14.
At the receiving sample, indices 13 and 18 both read one. Index 21
carries the new parity. The following update changes the higher natural
exactly when index 22 flips.

| Initial lower phase | Index 14 | Index 21 after eight samples | Next change of the higher natural |
|---:|---:|---:|---:|
| 6 | 0 | 0 | −1 |
| 14 | 0 | 1 | +1 |
| 8 | 1 | 0 | +1 |
| 0 | 1 | 1 | 0 |

The [replay](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_receive.py)
checks all four cases with initial higher values 1 through 4 over
two receiving visits. It decodes the lower natural modulo eight and
the higher natural modulo four. It also tests sixteen runs with replacement
suffixes, checking distinguishability at all 655 command boundaries.
The specific table and signs come from the finite replay. The
infinite theorem gives signed control at every width. These views
share the same data, so they do not supply two independently
controlled unbounded counters.

~~~sh
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_receive
lake build Rule30.BobbinLogicTailPrimeEpochSwitchSuffix
~~~
