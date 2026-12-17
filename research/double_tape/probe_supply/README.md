# One periodic supply and an unbounded live carry test

The entire initial row consists of blank cells to the west,
`11111110101010110` on sites −6 through 10, and the shifted
period-101 stock from site 11 eastward. There is no eastern
countdown marker. Every result below uses ordinary Rule 30.
At tick t a reading on ray j uses site j+t.

## A physical zero test at every opening

Let B = **517120**. At tick B·a, for any natural a, the
[retained counter](../probe_counter/README.md) reads 8a modulo
8·2^k at every precision k. Its increasing sequence of opening
dates is part of a single trajectory.

For the low k bits of a there is also an entirely local test.
Take the k-th carry ray J and q = floor((−7−J)/2). Starting at
the opening, observe J from offset 0 through q inclusive.

* All readings agree exactly when a is divisible by 2^k.
  For 0 ≤ a < 2^k this recognizes zero.
* On this branch, the common bit is floor(a/2^k) mod 2.
  At offset q+1 the cell toggles. The new bit is exactly
  the value on the same ray at opening a+2^k.
* Otherwise, some earlier instruction in this window toggles
  the cell. No binary decoder is needed for that distinction.

| k | J | q | First positive test opening a |
| ---: | ---: | ---: | ---: |
| 0 | −12 | 2 | 1 |
| 1 | −16 | 4 | 2 |
| 2 | −17 | 5 | 4 |
| 3 | −19 | 6 | 8 |

The last column lists the opening a=2^k with all lower digits
zero. Other openings can have masked values on J.
`clock.test`, `clock.active` and `clock.write` prove these laws.

The key is a general Rule 30 identity. A ray holds a constant
bit through q steps iff the 2q immediately higher rays start
zero. Indeed, one unchanged step forces both neighbors zero.
Applying the same condition to the next row recovers two
more initial zeros at each step. This is `blank` and `quiet`.

## What is physically transferred

At time P = B·2^k, tap k is high, every earlier tap is low,
and the entire region above tap k is back at its initial
setting. The transfer from P to 2P hands its receiving cell,
tap k+1, to the next transfer on the exact same row.
At 2P that cell is high and all earlier taps are low.

At each depth, on four visits of the same orbit, the input
b at tap k and the receiving bit d at tap k+1 realize all four
pairs. Every pair recurs after 4P ticks. The next P ticks take

```text
(b,d) → (NOT b, d XOR b XOR prior)
```

Here `prior` is the receiving bit at tick P. Within the transfer
there is one common offset u such that on all four visits
the receiving bit is d XOR a fixed bit and the OR of its two
physical neighbors is b XOR another fixed bit. These are the
literal operands of the local Rule 30 update at u.
`Driver.pair`, `Driver.command` and `Driver.pin` certify the
transfer, the common instruction, and the effect of changing
a single input on its inactive branch. Helper cells may differ
between the two unedited control histories.

## A change that reaches every later layer

Change only the newly written cell at offset u+1 of the
P-to-2P transfer. The input to the next layer is now low.
That ray keeps differing forever. At **every** deeper tap and
every positive multiple of its own P the nominal quiet window
contains an extra physical toggle after the edit. The exact
earlier tick can vary. The proof allows arbitrary intervening
changes in helper cells. Two unedited phases separated by the
earlier tap's P exhibit the same extra activity. See
`change.future`, `Disrupt.write` and `natural`.

An example at the first layer changes site **1034221** at
tick **1034237**. Read ray −17 from tick **2068480** for seven
ticks. The unedited history is **1111110**. The edited history
is **1010101**. At tick **4136960** on ray −19, the histories
are **11111110** and **01010101**.

The test also works for arbitrary initial material to the
west of the retained header. Keep the original cells above −8.
At any multiple of P, the quiet test on tap k holds iff the
initial cells from J+1 through −8 were all zero. This is
`stored`. A highest discrepancy persists in the moving frame,
so it must cause a toggle in every such window.

## Scope and reproduction

This gives an incrementing register, recurring local tests,
and unbounded downstream influence. The ray and observation
duration depend on k. A single fixed stationary detector for
all widths, an arbitrary decrement, and a programmable
two-counter loop remain open.

Lean names above are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply`.
The Python replay integrates temporal columns by prefix XOR.
It discovers the taps and contacts from the starting row.

```sh
lake build Rule30.DoubleTapeProbeSupplyClock
python3 -B -m unittest discover -s tests -p test_double_tape_probe_supply.py
python3 -B -m research double_tape_probe_supply 3
```
