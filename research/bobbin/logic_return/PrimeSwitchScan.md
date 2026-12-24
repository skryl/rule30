# A repeated two-bit word update in Rule 30

Every tick starts another sweep of a word of two-bit cells. Each cell
uses a state computed at the preceding cell, writes a new pair and
passes that same information on. A single physical 1 in a blank row
generates infinitely many different words under this update. Any
prescribed finite logical prefix can instead be loaded in two physical
bits per cell plus one inlet bit.

## Word operation

Let the incoming state be `(A,H)`. Read selector `X` and operand `Y`.
Compute the following two bits.

```
B = Y XOR (A AND NOT X)
K = X XOR (A OR H)
```

Pass `(B,K)` to the next cell. Write `(K, B XOR K)` here. Thus the
revised pair records **both bits of the outgoing state**. On the next
sweep the machine reads the revised pair. Equivalently, the two
branches write the following values.

| A | New selector | New operand |
| ---: | :--- | :--- |
| 1 | NOT X | Y |
| 0 | X XOR H | Y XOR (X XOR H) |

[Scan.decision and Scan.handoff](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScan.lean)
give both descriptions. The inverse uses just the written cell and its
predecessor, with the inlet replacing the predecessor at index zero.

## Where the word lives

Set the inlet bit at site −1, with zeroes at all sites to its east.
Ray `j` is physical site `t−j` at tick `t`. The inlet is always the
same pair of bits on rays 1 and 0. A sweep that starts at tick `t`
visits index `i` at tick `t+i`. Read four adjacent rays there.

| Ray | Meaning |
| ---: | :--- |
| 2i | H |
| 2i+1 | A |
| 2i+2 | X |
| 2i+3 | X XOR Y |

One Rule 30 tick writes K on ray `2i+2` and B on ray `2i+3`.
They serve both as the next state in this sweep and as the new cell
at index `i` of the following sweep. Consecutive sweeps overlap.
[Scan.whole](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanPhysical.lean)
proves the recurrence at every position and time.

There is also a simultaneous representation. To encode cell `i` on
the starting row, apply the inverse sweep `i` times, keep cell `i` and
write its selector and XOR pair on the two corresponding rays. Any
dummy inlet works in that conversion because its influence cannot
reach cell `i` in just `i` inverse steps.
[Scan.flatten](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanFlat.lean)
proves this identity for the entire row. [Scan.forever](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanInstall.lean)
initializes any finite prefix and gives both representations forever.
The western exterior is arbitrary, and the encoding of the word is the
same for both inlet settings.

## Infinitely many different words

With only site −1 initially high, all diagonal cells initially read
`(0,0)`. The next sweep reads `(1,0)` everywhere. These first writes
occur at successive physical ticks, one for each position.

[Scan.separate](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanBlank.lean)
distinguishes any two dates separated by `k > 0` within the first
`k` cells. The key is to apply the abstract inverse with the high
inlet to an all-blank word. Each inverse step extends its nonzero
support by exactly one cell. Equality through those cells on the
forward trajectory would contradict this inverse calculation.

At the same time, every prefix of length `n` returns after `4^n` ticks.
This upper bound works for **every** initial word with constant inlet.
Consequently [Scan.deep](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanPeriod.lean)
finds differences beyond any fixed number of cells on one and the same
orbit, even when measuring both prefixes on simultaneous physical rows.

## Direction and remaining limitation

[Scan.no_return](../../../Rule30/BobbinLogicTailPrimeEpochSwitchScanPrefix.lean)
proves that equality of any prefix is preserved and reflected at
every time for a common inlet. Higher cells can never report back
into lower indices. In particular, any detector confined to a fixed
prefix of this constant-inlet machine has a finite period bound.
A return path would require a different orientation or a moving
representation. The single-bit orbit distinguishes unboundedly many
dates. It does not give independently chosen new data at each date or
a simulation of a universal source.

## Replay

The [independent word implementation](bobbin_logic_return_tail_prime_epoch_switch_scan.py)
compares both encodings to exact Rule 30 light cones. The
[tests](../../../tests/python/bobbin/test_bobbin_logic_return_tail_prime_epoch_switch_scan.py)
check all two-cell words with both inlets, and the single-bit orbit
through 128 sweeps.

```sh
make orbit_fast
python3 -m research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_switch_scan
python3 -m unittest tests.python.bobbin.test_bobbin_logic_return_tail_prime_epoch_switch_scan
lake build Rule30.BobbinLogicTailPrimeEpochSwitchScanPeriod
```
