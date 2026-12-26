# Three binary words, a live carry and a pulse counter

One Rule 30 orbit adds three independent binary words from low to
high digits. The carry entering a record is a trit. The physical
marker left by one record drives the next. [The all-prefix
theorem](../../../Rule30/SuccinctTernaryStream.lean) holds at every
digit, even past the ends of the input words.

A second, fixed layout counts every outgoing carry of two. The
stored count gates later arithmetic at known dates. In one use of
this layout, [a single cell](../../../Rule30/SuccinctTernaryMeterFlash.lean)
reports the **first index where all three words are high**. The
processor continues counting later intersections. Both the carry
and the count can be read directly from ordinary spacetime bits.

## The ripple

Let c₀ = 0. At index j use the three digits a, b, d, with zero
extension. Write N = cⱼ + a + b + d. The sum digit sⱼ is N modulo
two and cⱼ₊₁ = ⌊N/2⌋. For any prefix length k, the low k sum bits
plus 2ᵏ cₖ equal the sum of the low k bits of all three operands.
Two more zero records beyond the longest input always finish the
addition.

Number rays from the east, so ray R at tick t is ordinary site t−R.
For the basic adder, put T = 10 + 122544 j and R = 35 + 173282 j.

| Tick | Ray | High exactly when |
| --- | --- | --- |
| T+2 | R | cⱼ = 0 |
| T+3 | R | cⱼ = 2 |
| T+4 | R | cⱼ = 1 |
| T+63051 | R+89152 | sⱼ = 1 |

For example, [a first record](../../../Rule30/SuccinctTernaryKeep.lean)
(x,y,0) puts x AND y into the carry. Each of n records (0,1,0)
propagates this bit. A final (z,0,0) produces the XOR with z and
writes x AND y AND z as the next carry. All four formulas apply
unchanged for n = 0.

### Nineteen fields

The [fixed record](../../../Rule30/SuccinctTernaryRecord.lean)
uses the [X, L, H fields](MERGE.md). Letters in capitals read the
indicated digit. The constants p, q, l, i mean X at zero, X at one,
L at zero and H at one. Starting marker labels 2, 0, 1 represent
carries 0, 1, 2 in that order.

| Fields | Digit | Meaning after the fields | Cumulative rays | Cumulative ticks |
| --- | --- | --- | ---: | ---: |
| `lLL` | a | cⱼ+a, labels 1243 | 22050 | 15588 |
| `XXX` | b | (cⱼ+a+b) mod 4, labels 3012 | 50808 | 35928 |
| `qXXX` | d | N mod 4, labels 2301 | 89152 | 63048 |
| `pipXX` | a | Partial carry decision | 139410 | 98592 |
| `Xlpl` | b | cⱼ₊₁, labels 201 | 173282 | 122544 |

Six possible totals would not fit injectively into five marker
labels. The fourth and fifth groups reread a and b. For residues 2
and 3 the carry is always one. For residue 0 the carry is two
exactly when a OR b holds. For residue 1 the corresponding test is
a AND b. These facts follow from 0 ≤ cⱼ ≤ 2 and 0 ≤ N ≤ 5.

The launch has a 36-cell header, an eastern blank and the all-zero
record as the western period. If L is the maximum operand width
the finite patch has 36 + 173282 L cells. At initial site
−36 − 173282 j − i, only the following
[eleven offsets](../../../Rule30/SuccinctTernaryWires.lean)
depend on data. Each is an uncomplemented copy of one input.

| Digit | Offsets i |
| --- | --- |
| a | 11835, 19185, 126793, 136379 |
| b | 28605, 38191, 47777, 145965 |
| d | 66949, 76535, 86121 |

The input code is three concatenated [compact words](SUCCINCT.md).
Repetition boundaries can differ between words. Neither the number
of observations nor any sum or carry is part of this code.

## Letting the count gate a later operation

The [second layout](../../../Rule30/SuccinctTernaryMeter.lean)
adds a fixed 8912-cell read before each adder and a 12940-cell
conditional increment after it. [The same eleven input
pins](../../../Rule30/SuccinctTernaryMeterWires.lean) shift by 8912 sites.
All new cells are constants.
Replace 173282 by 195134 in the launch formula. The western
period is one entire new zero record. Let Hⱼ count the outgoing
carries equal to two among records 0 through j−1. Put

    T = 10 + 137904 j
    R = 35 + 195134 j.

At T, [the physical state](../../../Rule30/SuccinctTernaryMeterState.lean)
has Hⱼ pulses of twelve ticks each ahead of the incoming trit.
At T+192 on ray R+266 a nondestructive monitor gives Hⱼ > 0.
To read the amount exactly, probe ray R at T+12q with offsets
2, 3, 6. The first slot q whose bits differ from 011 is
[exactly Hⱼ](../../../Rule30/SuccinctTernaryMeterRead.lean).
Read offsets 2, 3, 4 in this slot for the same three carry tests
as above.

The following [raw cells](../../../Rule30/SuccinctTernaryMeterGate.lean)
show how Hⱼ controls the new arithmetic. No behavior after the true
marker is needed.

| Tick | Ray | q < Hⱼ | q = Hⱼ |
| --- | --- | --- | --- |
| T+69266+12q | R+98064 | 0 | N mod 4 = 0 |
| T+69267+12q | R+98064 | 1 | N odd |
| T+69268+12q | R+98064 | 0 | N mod 4 = 2 |
| T+116786+12q | R+165258 | 0 | N ≥ 4 |

In the last row [field seventeen](../../../Rule30/SuccinctTernaryMeterCut.lean)
has placed exactly the totals four and five in label 2. Its bit is
low on every preceding pulse. Thus **q = 0 marks precisely the
first outgoing carry of two**. The following fields complete the
carry and increment the counter whenever that carry is two,
including all later occurrences. No observer supplies a decision
or resets a state.

## Counting intersections

[Replace each digit](../../../Rule30/SuccinctTernaryMeterMap.lean)
of the first two words by x100 and y100 respectively, and each
digit of the third by 0z00. This substitutes inside each literal
and preserves every repetition. Encoded size grows by a factor of
at most twelve. Each word ends with its own zero extension, so
the constant one also disappears when its digit is absent.

[At the start](../../../Rule30/SuccinctTernaryMeterCycle.lean) of
operation k, record 4k sees c = 0 and a count of the earlier triple
intersections. Its three gates at q = 0 give a zero-count NOR of x
and y, the OR of a positive count with their XOR, and a zero-count
AND. The unmasked product x AND y goes into the actual carry.
At record 4k+1 the next carry is two exactly when x, y and z are
all high. The final two records restore c = 0 while retaining the
updated count. This works for every k, including the infinite
zero suffix.

In particular let j = 4k+1. At t = 116796 + 137904 j, the ordinary
site t − 165293 − 195134 j is high iff k is the first triple
intersection. With no intersection these sites stay low forever.
For [an arbitrary balance n](../../../Rule30/SuccinctTernaryMeterBank.lean),
give each word n repeated ones and then an independent bit. At
j = 4n+1, all slots q < n of the last table row are low and slot
n gives the new triple product. Every subsequent cycle retains
exactly n plus that product in its readable pulse train.

These are moving observations on a processor that keeps running.
They require an external reader and give no intrinsic halt. The
counter gates physical outputs and shifts later markers. No jump
back to an earlier instruction or counter-directed choice of
future program has been established. The expanded patch and
elapsed time may be exponential in the compact input length.
There is no new explicit lower bound or universality claim.

## Reproduction

~~~sh
make orbit_fast
lake build Rule30.SuccinctTernaryKeep Rule30.SuccinctTernaryMeterBank Rule30.SuccinctTernaryMeterWires
python3 -m unittest discover -s tests/python/general -p 'test_complexity_ternary*.py'
python3 -m research.general.complexity.ternary --backend avx512
python3 -m research.general.complexity.ternary_meter --backend avx512
python3 -m research.general.complexity.ternary_cycle --backend avx512
~~~

The same commands with `avx2` give the same raw decisions. The
[adder runner](ternary.py) checks every carry and digit triple
using preceding records to generate the incoming carry. The
[meter runner](ternary_meter.py) checks the count sequence
0,0,1,2,2,2,2,3,4 on three copies of 11100111. The
[cycle runner](ternary_cycle.py) checks two consecutive triple
intersections. The first-hit cells are 1,0 while the count rises
from zero to two.
