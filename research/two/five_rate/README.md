# One live decision changes an unbounded transfer

At tick 9 a single Rule 30 cell reports Y zero. Its value controls
how many INCY instructions each positive X test buys. After i X
decrements, two runs differing only at that cell have **Y values
differing by i**. Both enter the same Y test loop, which now runs
for different lengths. The two corresponding physical Y tests
disagree at exactly X consecutive openings in the final section.

[Rate.simulation](../../../Rule30/TwoFiveRateSimulation.lean) implements
`Two.Realizes` with a stationary 137-cell detector, accepting all
natural inputs. There are no external waits, tape updates or edits
during ordinary execution. The one-cell change is a diagnostic copy.

## Ordinary program

| Label | Instruction | Positive or next | Zero |
|---|---|---|---|
| start | DEC Y | fast | slow |
| slow | DEC X | pay1 | even |
| fast | DEC X | pay2 | even |
| pay1 | INC Y | slow | |
| pay2 | INC Y | extra | |
| extra | INC Y | fast | |
| even | DEC Y | addOdd | stop |
| odd | DEC Y | addEven | sink |
| addOdd | INC X | odd | |
| addEven | INC X | even | |
| sink | DEC Y | sink | sink |
| stop | HALT | | |

Write x and y for the inputs and r for max(0,y−1). The first test
leaves the same residual r in either diagnostic run. The slow path
returns with Y = r+x and the fast path with Y = r+2x. Now each Y
debit restores one X unit. When Y reaches zero, stop on even and
loop forever on odd. The actual halt condition is x even if y = 0,
and y odd otherwise.

On input (3,1), the compact replay gives the following launches.
The zero bit is read five ticks after each listed launch.

| Launch tick | Ordinary registers | Edited registers |
|---:|---|---|
| 39 | (3,0) | (3,0) |
| 91 | (2,2) | (2,1) |
| 143 | (1,4) | (1,2) |
| 195 | (0,6) | (0,3) |
| 247 | (0,6) | (0,3) |
| 403 | (3,3) | (3,0) |
| 559 | (6,0) | In the nonhalting sink |

The physical Y tests disagree at ticks 408, 460 and 512. Both
terminal test cells read one at tick 564. The detector fires at
tick 5165 on the ordinary run and stays silent on the edited run.
For every odd x, [Rate.reverses](../../../Rule30/TwoFiveRateBoard.lean)
proves the one-cell change reverses eventual detection.

## Physical instruction tape

After a three-turn first command the tape consists of the following
letters. The expressions give repetition counts, with no execution
history or computed parity required.

```
A^x  D  C^(x+r)  E^x  D  M^(x+r)  N^x  A
```

Each letter is a pair of [five-state keys](../five_maps/README.md).
The last two unary fields are immutable copies that permit reading
both register values from the current position. The first A after
these fields ends the scan.

| Letter | Keys | Header, low bit first | Purpose |
|---|---|---|---|
| A | 0,0 | 101 | One outward X unit or final marker |
| D | 6,1 | 110 | Change direction or finish |
| C | 5,0 | 100 | One common returning Y unit |
| E | 2,1 | 111 | One returning Y unit in fast mode |
| M | 1,3 | 010 | Copy of common capacity |
| N | 3,1 | 000 | Copy of optional capacity |

Let n = 121 + 20x + 8r and k be the guard length. The first Y
test is at site 6(n+k)−1. [Rate.decideY](../../../Rule30/TwoFiveRateGate.lean)
proves that flipping only the computed output there at tick 9
selects the opposite packet at tick 39 with the entire unread tape
preserved. The ordinary execution is the no-edit case.

The letter cursor starts at site 6(n+k)−18 at tick 39. Advance
24 sites west every 52 ticks. Read offsets −13 through −11 for the
header. During the outward transfer bit 7 of the packet gives the
rate. During the return bit 2 gives the rate and its XOR with bit
7 gives the PC parity. Site −1 five ticks after each launch reports
the relevant X or Y zero bit. This also holds along the full E
section after the slow arm reaches its terminal label.

[Rate.disagree](../../../Rule30/TwoFiveRateFlight.lean) gives the literal
X-long disagreement and the common final one. The first E test
occurs at tick 44 + 52(2x+r+1). [Rate.redirected](../../../Rule30/TwoFiveRateSimulation.lean)
connects the modified orbit to source execution from the opposite
transfer label with the original X and residual Y.

## Reading the counters

Let U and V be the copied common and optional capacities, and
b be the current rate bit. Put W = U + bV.

* With a outward A letters remaining, X = a and Y = W − (1+b)a.
* With c common and e optional return letters remaining, Y = c + be
  and X = W − Y.

[Reads.unique](../../../Rule30/TwoFiveRateRead.lean), `Forward.read` and
`Back.config` establish that the rigid header scan and the two
current packet bits determine exactly one full configuration at
each launch. The scan starts at the current cursor and reads forward
on the orbit. It does not require a record of elapsed time, the
initial counters or an external mode. The alarm itself uses no scan.

The standard installation uses k = 2048n and has length 72(n+k)+8
between a period-two left tail and a blank right tail. The detector
uses sites −64 through 72 and the sole possible hit is at tick
13(n+k)+4. [Rate.tested](../../../Rule30/TwoFiveRateCompact.lean) accepts
the replay's smaller multiple of eight after the strip test passes.

The optional field reserves capacity in advance. Its length is an
unconditional unary copy of x. The live control changes the amount
actually credited and debited. All active transfers end within this
finite tape. Further work is required to renew the input stock for
another such cycle indefinitely.

```sh
lake build Rule30.TwoFiveRateCompact
python3 -m unittest discover -s tests -p test_two_five_rate.py
python3 -m research two_five_rate 3 1
python3 -m research two_five_rate 3 1 --edit
```
