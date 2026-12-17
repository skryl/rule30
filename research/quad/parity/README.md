# A parity recurrence with a fixed Rule 30 detector

The stationary 272-tick controller can start one tick before its read.
At this phase, the entire register to the right of site 1 is free.
Each finite input starts an infinite sequence of visits. A visit is
one ordinary Rule 30 evolution for 272 ticks. This equality of whole
rows holds after reports as well as before them.

There is also a repeated sensitivity result. Start with up to six
input bits at sites 2 through 7. Site 8 and every site to its right
are initially blank. **In every pair of visits after the first,
one read is sensitive to two different actual values at site 8.**
Seven to twelve ticks before that read, site 8 takes both values.
At one of the zero ticks, changing just the zero to a one reverses
the read. At a different tick, changing just the one to a zero also
reverses that same read. Each comparison is a separate ordinary
evolution after a single change. The original evolution has no
interventions.

## The register and clock

Number the input bits from low to high. Site 2 holds the low bit.
Write the input as a nonnegative integer a with an infinite suffix
of zero bits. Site 1 is zero. Sites at or to the left of zero have
a common fixed controller. The left tail is periodic after a fixed
finite guard. The right tail has period one. Only the raw input
bits vary.

Take Q to be the following 272-bit block, with its low bit at site
−270 and high bit at site 1.

```text
7b27ae4fb597441b536af95bab82ac780a8c689992d39d37852f5a54757368e5db60
```

The entire integer transition is this function.

```python
def next_word(a):
    x = Q | (a << 272)
    for _ in range(272):
        x ^= (x >> 1) | (x >> 2)
    return x
```

Each inner update is Rule 30 in coordinates moving one site right.
At time 272 n the whole row equals the initial controller with the
nth iterate in the register. Distinct words have distinct successors.
A positive word gains exactly 272 bits of length per visit.
At time 272 n + 1 the bit at site 1 is the complement of the low
bit of that iterate. The fixed 27-site detector fires at precisely
these times with an even iterate. The detector never fires at another
time. Site −20 at time 272 n + 30 carries the actual low bit and
every ten ticks the next site to the right carries it, up to site 0.

For example, with a = 2 the first twenty visits report at ticks
1, 273 and 4081. With a = 1 they report only at 1633. Zero itself
starts with a report and has a later report at 2449.

## Which sites control the detector?

Write T for the read time, 272 n + 1, with n positive. A pair (d, j)
means that toggling a single site j at time T − d reverses the value
at site 1 and the fixed detector at time T. The two rows agree
through site 0 at the read.
In the comparison, the carrier returns with the opposite value 237
ticks later. The fixed left interface through site 1 returns after
271 ticks. The rightmost difference is exactly j + d + m at time
T + m for every m. This last assertion follows from left permutivity.

| Condition | Guaranteed pairs |
| --- | --- |
| Any read after the first | At least one of (15, 7), (10, 5), (3, 4) |
| Previous read silent | Both (19, 15) and (7, 8) |
| Current read reports | (11, 8) at a zero and one of (12, 8), (8, 8), (7, 8) at a one |
| Previous and current reads both silent | (7, 8) at a zero and (9, 8) at a one |

Consequently any read that reports, or that follows a silent read,
admits both comparisons at site 8. One of each pair of consecutive
reads after the initial read meets that condition. The proof gives a
uniform time bound. After any tick u there is a qualifying read for
which both site-8 changes would fall strictly after u and at most
549 ticks after u. All these properties hold for arbitrarily large
inputs too. The six-bit restriction is needed only for the statement
that site 8 is beyond the input.

## Restoring a later value at the same site

For the same qualifying read, site 8 controls a later value at
site 8. There are two relevant instants. For a report the first is
12 or 13 ticks before the read and the second is 11 ticks before it.
For consecutive silent reads they are 9 and 7 ticks before the
second read. Denote the ordinary first value by c and the ordinary
detector output by b.

Set the first value to p in a comparison. At the second instant,
site 8 now holds c XOR p. Without another change the detector
outputs b XOR c XOR p. If the second value is set to q, the detector
outputs b XOR q for either p. In particular, restoring only the
second value to its ordinary zero restores the original detector
result. The first change still leaves a difference traveling right
forever. These two controls and the two opposite-value tests above
concern the same read, although the selected instants may differ.

The checks work backwards over sets of finite prefixes. To certify
a toggle, intersect a set forcing a particular read with the set
forcing its opposite after permuting the indices by a one-bit flip.
Both sets certify the necessary controller responses. A union and
a preimage express the choice to use one of several possible times.
The outer bit beyond the checked prefix may vary at every step.

## The earlier clock at site 15

A silent read guarantees that 19 ticks before the next read, sites
1 through 14 equal 0x24a and the left controller is fixed. At this
earlier clock, site 15 is the low bit of a new unrestricted word.
Eighteen ticks later, sites 2, 3, 4 and 5 equal b, 1, b and 1 − b
for b the value at site 15. The detector reports one tick later
exactly when b is zero. This works for every right exterior.

For this clock replace Q by P in the same integer transition.

```text
092aea0b58847e128f84d12aa0b42ae1554dbb53aacd34f046c67e80a91455492f57
```

An odd word at site 15 returns the whole earlier interface after
272 ticks. The first even word gives the first report 19 ticks after
its visit. From either parity one may switch to the unconditional
clock by applying 18 moving updates to
`(P >> 241) | (a << 31)`. This map preserves the low bit.
Conversely an odd input at site 2 reaches the earlier interface in
254 ticks by applying 254 moving updates to
`(Q >> 31) | (a << 241)`. The two eventual-even questions reduce
to one another by these maps.

A single toggle at site 15 after a silent read changes the whole
subsequent trajectory according to an explicit formula. Edit just
the low bit of the earlier word and switch clocks. Iterate the
unconditional transition on the resulting integer for every further
visit. Comparing the two possible edits, the highest differing bit
is 31 + 272 m at the mth such visit, numbered from zero.

## Replay and Lean proofs

Run `python3 -m research quad_parity --check` for a comparison with continuous
packed rows and one-site diagnostics. Try `--word 2 --rounds 20`
or `--tap --word 9 --rounds 20` for the two clocks. The script uses
the controller constructor from `quad_station.py`.

Import `Rule30.Quad.ParityMediate`. The names below are relative to
`Rule30.Quad`.

| Theorem | Content |
| --- | --- |
| `Parity.encoded`, `Parity.correct` | Raw bits with fixed periodic tails and the eventual-even reduction |
| `Parity.whole`, `Parity.reports`, `Parity.signal` | All visits, all detector ticks and the return signal |
| `Tap.encoded`, `Tap.first` | Site-15 input and exact first-report time |
| `Parity.reduction`, `Parity.converse` | Reductions between the two clocks |
| `Parity.transfer`, `Parity.continuation`, `Parity.stored` | Conditional read at site 15 and the exact trajectory after a change |
| `Parity.Choice.each`, `Parity.Choice.fixed` | Single-site choices at each read and every adjacent pair |
| `Parity.Choice.Sensitive.exact` | Reversed report, full carrier return and rightmost difference |
| `Parity.Choice.consecutive`, `Parity.Choice.repeated`, `Parity.Choice.fresh` | Both observed site-8 values directly control the same read at bounded gaps |
| `Parity.Choice.Link.joint`, `Parity.Choice.Link.Chain.mediate`, `Parity.Choice.Link.retained` | Transfer at the same site, restoration of one value and permanent outward difference |

The read sites in these direct tests remain bounded. The increasing
address is where a difference persists. It is open whether changing
that distant address alone can reverse a later fixed detector read at
arbitrarily large distances. The parity recurrence has no established
reduction from a universal computation.
