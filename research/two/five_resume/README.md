# Continuing after a variable working time

[The measured Compass magnitude](../five_arrival/README.md) sets the
number n of complete countdown passes before a signed write. This
extension supplies a **new guarded input and the next finite tape**
after the write. Both possible durations can feed another such
instruction. No future branch results are supplied to the compiler.

Import `Rule30.TwoFiveVelocityChain` for finite compositions and
`Rule30.TwoFiveVelocityPort` for the separate modulo-four clock.
Names below are relative to `Rule30.Two.Feedback.Five`.

## Common continuation

Start at a Compass record of magnitude max(0, 576n−8). Given w
cells of desired continuation, choose n divisible by

```
S(w+2), where S(d) = 4^floor(d/3) 2^(d mod 3).
```

Zero is allowed. One common prefix of 7569+w cells works at every
such length. [`Arrival.handoff`](../../../Rule30/TwoFiveVelocityResume.lean)
proves that at tick 6604+129280n, physical site −965+129280n
holds [n>0] XOR an optional polarity bit. Its right neighbor is a
one. The w sites immediately to its left give the prescribed
continuation, exactly and in order.

The mechanism uses two distinct properties of Rule 30.

* The two fronts supply the same first nineteen collision bits.
  At ray 203 the zero arrival has 0 and the positive arrival has 1.
  The next ray is 1 for the zero arrival. With the signed decrement
  3→2 these [two profiles](../../../Rule30/TwoFiveVelocitySense.lean) issue
  the guarded signal fourteen ticks after the collision. No cell
  below the output ray distinguishes the profiles if the corresponding
  lower input strip agrees
  ([`Contact.clean`](../../../Rule30/TwoFiveVelocitySignal.lean)).
* Before arrival, the arithmetic header repeats after 129280 ticks.
  Four such periods restore three more rays. A remaining one or two
  rays cost a factor of two per ray. The [restoration proof](../../../Rule30/TwoFiveVelocityRestore.lean)
  applies this bound to the continuation and two guard-producing
  cells. The controller inverts the desired strip through the write
  and the preparation only once.

## A finite sequence of timing decisions

[`Adaptive.execute`](../../../Rule30/TwoFiveVelocityAdaptive.lean) runs any
finite list of cards on a single finite patch with blank tails.
`Adaptive.input` takes a list and an initial bit. Its two versions
differ only at the origin.

| Card | Effect |
|---|---|
| `ordinary d` | Run any fixed-duration guarded operation. |
| `debit d` | Run the full signed countdown and base-four conditional subtraction in d. The next bit is its borrow. |
| `branch inv k` | Use the incoming bit to select a duration. Return it XOR inv. |

With w cells needed by the remaining list, the timing card sets
n=(k+1)S(w+2) and c=576n−8. In the [growth interval](../five_velocity/README.md)
the measured magnitude goes through either all zeros or 1 through c.
The resulting countdown lasts zero or n full passes. Each opening
has a raw signed observation. The last one performs the decrement.

| Quantity | Incoming 0 | Incoming 1 |
|---|---:|---:|
| Time | 122+472320n | 122+601600n |
| Rays consumed | 7712+940c | 7712+940c |
| Outgoing bit | inv | 1−inv |

[`Adaptive.pass`](../../../Rule30/TwoFiveVelocityChain.lean) proves the
observation sequence and exact transfer of the remaining tape.
The construction has one live bit between cards. Its cost is severe.
Each timing card needs a delay exponential in the width of everything
after it, so repeated cards can require a tower of exponents. The
finite proof gives no infinite timing program.

## A second register measures elapsed passes

An independent variant takes a signed operand of one, decremented
on the final opening. An adjacent digit D occupies the two added
cells and can have any initial value from 0 through 3. There is
no divisibility condition on n. At opening i, for 0≤i≤n,
the adjacent digit follows this rule modulo four.

```
before = D − i
after  = D − i + [i=n]
```

[`Arrival.Fitted.clock`](../../../Rule30/TwoFiveVelocityPort.lean) proves
both samples. Thus the duration itself changes an arithmetic value.
For initial D=2 and even n, the final pair at tick 6602+129280n
is a guarded bit reporting [n mod 4 = 0]. This measurement uses a
different signed header from the common continuation above.

## Raw checks

```sh
lake build Rule30.TwoFiveVelocityChain Rule30.TwoFiveVelocityPort
python3 -m unittest discover -s tests -p test_two_five_resume.py -v
```

Build `orbit_fast` and `preload_fast` first for the large cone
tests. [The Python checker](two_five_resume.py) reads the physical
signed result, outgoing bit, guard and restored cells. A longer
optional check includes the entire growth interval on two inputs
differing only at site zero.

```python
from research.two.five_resume.two_five_resume import branch

for q in (0, 1):
    print(branch(q, target="1"))
```

```text
Signal(tick=1889402, site=-276550, after=2, flag=0, guard=1, tape='1')
Signal(tick=2406522, site=240570, after=2, flag=1, guard=1, tape='1')
```
