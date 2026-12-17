# Repeated one- or three-unit counter transfers

One fixed two-counter machine repeatedly transfers X into Y at a
rate selected by a Rule 30 cell. A second loop consumes the actual
Y amount and returns one X for every two groups. The final zero
test of an odd number of groups writes the opposite bit. **That
very site selects the next transfer rate.** The machine can make
arbitrarily many of these switches under one stationary detector.

The ordinary instruction table has 17 phases, each with two labels,
and HALT. It accepts arbitrary natural X,Y and either initial control
bit B. The code is [Rates.machine](../../../Rule30/CompassGrowthCounterRates.lean).
The two incoming labels use identical launches except for one site.

## The loop

First drain the initial Y by DECY, toggling the bit on each
successful debit. Enter the send loop with X unchanged, Y zero
and control B XOR (initial Y modulo 2).

At the start of a transfer write n for the current X and b for
the incoming bit. A low selector pays one unit and a high selector
pays three. Each successful send takes four ordinary ticks.

| Selector | X test and three payment instructions | Effect |
|---|---|---|
| low | DECX, INCY, INCY, DECY | X−1, Y+1 |
| high | DECX, INCY, INCY, INCY | X−1, Y+3 |

The zero X exit and one further zero X test take two ticks.
Both invert the control, so it is restored on entry to withdrawal.
The registers now hold (0,n) or (0,3n). This difference is
unbounded in one fixed program.

| Selector | Three instructions consuming one group | Y consumed |
|---|---|---|
| low | DECY, INCY, DECY | 1 |
| high | DECY, DECY, DECY | 3 |

Every second successful group is followed by INCX. The next group
starts with a DECY zero test. After r groups, with s = n−r still
to go, the registers are exactly (⌊r/2⌋, (1+2b)s). The test pin
at that visit is high exactly for s = 0. On empty Y the source
distinguishes three situations by its current label.

* With an odd number of groups, the zero test inverts b and starts
  the next transfer immediately.
* With a positive even number, a second zero test restores b
  before the next transfer.
* With no groups, a final zero test enters HALT for low or a
  perpetual live loop for high.

Each positive leg therefore resumes with X = ⌊n/2⌋, Y = 0 and
bit b XOR (n modulo 2). For X = 2^r−1 the selector changes
on each of r successive positive legs. The halting condition
is that the following expression is zero.

```text
B XOR (initial Y modulo 2) XOR (popcount(initial X) modulo 2)
```

Here popcount is the number of ones in the binary expansion.

## Physical gates and alternatives

Let L be the length of the prepared [control line](../counter_line/README.md).
At tick t its selector is at j = 13 + 105L − t. The actual sites
j−2,j−1,j hold (F,0,b), so the next selector at j−1 is F XOR b.
For each DECJZ after the introductory loop F is the tested register's
zero flag. During the introductory loop F is Y's positivity flag.
For each INC it is zero. The proof covers every tick up to the last
write. In particular it includes the tests inside each group.

At **any** tick from 0 through L, flipping just the selector reverses
the eventual answer of the same fixed detector. At transfer starts
there is a stronger statement. Overwriting the site with either bit
chooses that arm with the same X and Y. Every remaining gate agrees
with the chosen source suffix. The halting answer and the absolute
detector deadline remain valid on that alternative trajectory.

The line starts at site 6 on the fixed period-143 left exterior and
blank right exterior. It has 8 + 105L cells with L ≤ 19X + Y + 5.
The stationary 0011 detector at sites −2 through 1 has first hit
209L + 26 on halting inputs and remains quiet forever otherwise.
The nonhalting simulation continues through all later ordinary ticks.
The physical selector claim ends at L.

## What the compiler supplies

The input is B, a framed little-endian X and a final little-endian Y.
Each X bit is preceded by a 1 and the field ends with 0. Each
amount has at least one digit. The constructor supplies the normalized
group calendar by repeatedly halving the initial X. It never needs
the live arm, the actual Y amounts, the later selector values or
the final parity. Specifically, a positive group takes three ticks
at either rate, with a fourth tick for every second group.
Consequently the dates of normalized zero tests coincide across
the two rates. The arithmetic interpretation uses the remaining
group count and live bit. The explicit physical sites carry the
selector and tests. The construction has no separate bank of
counter digits.

The X value at successive transfer starts decreases. This proves
arbitrarily many finite alternations, with a decidable halt bound.
A run with infinitely many new arithmetic choices and a controller
that can change the normalized calendar remain open.

## Reproduction

```sh
lake build Rule30.CompassGrowthCounterRatesInput
python3 -m research compass_growth_counter_rates 7 1 --backend python
python3 -m research compass_growth_counter_rates 7 1 --flip 57 --backend python
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_rates.py'
```

For X = 7, Y = 1 and initial low, the first three rates are 3,1,3
and the peak Y amounts are 21,3,3. The first stationary hit is
tick 20090. The first withdrawal finishes at tick 56 and writes
the next selector at tick 57. Flipping just that site changes the
following peaks to 9,1 and gives permanent silence. Both launches
have 96 prepared instruction ticks. Python checks every physical
gate triple and socket, the ordinary source table and every detector
sample through 20090. The infinite statements follow from Lean.

The namespace is `Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates`.

| Results | What they prove |
|---|---|
| [Path.physical](../../../Rule30/CompassGrowthCounterRatesPath.lean), [sendOne and payOne](../../../Rule30/CompassGrowthCounterRatesBlocks.lean), [returned and half](../../../Rule30/CompassGrowthCounterRatesTransfer.lean) | Every actual instruction and both arithmetic rates |
| [rounds and outcome](../../../Rule30/CompassGrowthCounterRatesChain.lean), [physical and deadline](../../../Rule30/CompassGrowthCounterRatesWire.lean), [simulation](../../../Rule30/CompassGrowthCounterRatesSim.lean) | Halting criterion and all-time detector |
| [Visit.earned](../../../Rule30/CompassGrowthCounterRatesVisit.lean), [Visit.withdrawal](../../../Rule30/CompassGrowthCounterRatesMeasure.lean), [Visit.returned](../../../Rule30/CompassGrowthCounterRatesReturn.lean) | Amounts at each test and exact output-to-next-rate handoff |
| [Visit.restart and future](../../../Rule30/CompassGrowthCounterRatesEdit.lean), [every](../../../Rule30/CompassGrowthCounterRatesReverse.lean) | Same-register alternative continuations and sensitivity at every tick |
| [alternating and linear](../../../Rule30/CompassGrowthCounterRatesAlternating.lean), [single and correct](../../../Rule30/CompassGrowthCounterRatesInput.lean) | Repeated changes, input size and binary launch |
