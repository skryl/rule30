# A zero-dependent write and a nine-cell counter alarm

A [Chip](../chip/README.md) program carries both an accumulator bit
and an unbounded balance. Put the balance at one. Each instruction
applies any Boolean function to the accumulator and a fresh bit.
The result becomes the next accumulator. A zero result adds one to the
balance. A one subtracts one.

**One fixed observation at every tick reports the first zero exactly.**
At time t read nine adjacent cells in increasing order beginning at

```text
−4 − floor((573t + 14430) / 1351).
```

Report when they spell `101101011`. A finite control can move the
observation window by repeating 1,351 steps and advancing left 573
sites in each period. The test uses no program data or previous
measurements.

There is also a local physical effect. At a countdown visit Rule 30
writes a bit indicating positive or zero. Two ticks later this bit
has selected which member of a pair to change. On a positive visit
the entire waiting instruction deck returns after 15 ticks with the
lag reduced by one. On zero it starts executing.

The observation moves. There is no assertion about a fixed stationary
detector or about unrestricted occurrences of the word. The physical
choice changes a write and controls release versus waiting. The
instruction after release still comes from the same preloaded stream.
There is no demonstrated branch from the counter zero flag into an
arbitrary next operation while retaining the count. The construction
does not establish Turing universality.

## Replay

```sh
make orbit_fast
python3 -m research watch_head_gauge 0001000 --diagnostic
python3 -m research watch_head_gauge 000100
python3 -m research watch_head_gauge 011 --tables a68
python3 -m unittest discover -s tests -p 'test_watch_head_gauge.py'
```

Data are read from left to right. The default is a fixed sequence
of XOR instructions. The third command uses hold, XOR, AND.
Hex table f has output bit Q+2D for accumulator Q and data D.

The first command starts with zero, then XORs three zeros, a one
and three more zeros. The computed one reverses the count motion.
The balance after each instruction is 2, 3, 4, 3, 2, 1, 0. The
first report is at tick 4,721, site −2,017. The second command ends
one bit earlier and remains dark forever.

| Instructions completed at the corresponding release | Visit tick | Physical site y | Lag in beats | Write | Target changed |
|---:|---:|---:|---:|---:|---|
| 1 | 668 | −294 | 1 | 1 | Left |
| 1 | 683 | −279 | 0 | 0 | Right |
| 3 | 2,019 | −867 | 2 | 1 | Left |
| 3 | 2,034 | −852 | 1 | 1 | Left |
| 3 | 2,049 | −837 | 0 | 0 | Right |
| 5 | 3,370 | −1,440 | 1 | 1 | Left |
| 5 | 3,385 | −1,425 | 0 | 0 | Right |
| 7 | 4,721 | −2,013 | 0 | 0 | Right |

Only the first visit of each group lies on the zero-test schedule.
Later rows in that group show how the remaining lag is consumed on
the same rays. A later release of a positive group is away from the
detector line.

## From an unbounded lag to a choice of address

Ray j at tick t means physical site j+t. A port with lag k will
receive the pulse in 15k ticks. Every earlier tick has the waiting
rail at that joint and undisturbed instructions below. At a visit
with y = j+t the actual cells satisfy this table.

| Quantity | Positive lag | Zero lag |
|---|---|---|
| Sites y, y+1 at t | 00 | 01 |
| Site y at t+1 | 1 | 0 |
| Site y−1 at t+2 | 0 | 1 |
| Target rays j−3, j−2 at t | 01 | 01 |
| Same rays at t+3, now sites y, y+1 | 11 | 00 |

Thus precisely one target changes. Flip only site y after tick t+1
in a separate experiment. The two later choices exchange. The
[write proof](../../../Rule30/WatchHeadGaugeWrite.lean) verifies both
substitutions, with no assumption on the distant upper cells.

The [countdown proof](../../../Rule30/WatchHeadGaugePair.lean) covers every
remaining lag. A positive visit restores the entire unused deck,
including the current data and opcode, after 15 ticks. The actual
pulse still arrives at the scheduled time. At zero the next
instruction consumes its physical accumulator in the ordinary way.

Two successive instruction results A and B shift the port 1,924
rays in 1,351 ticks. The new lag in beats is k+1−A−B. This includes
a positive increment, a hold and a decrement. The formula requires
a nonnegative new lag. It remains valid if the new port exists
before the old pulse has reached the earlier one.

## Proof of the alarm

After n instructions with h high results the pulse is at ray
j = −962n, time T = 683n−15h. Its balance z satisfies

```text
z = 1 + n − 2h
1351j + 1924T + 14430 = 14430z.
```

Thus a first zero can only occur after an odd prefix of length
2i+1. It arrives at exactly 668+1351i. At that time the four cells
immediately below the pulse and the five cells of its high marker
spell the alarm word at the required place. At the same prefix
with positive balance the lag at this time is z/2 beats.

Safety requires every intermediate tick. The [cone
checker](../../../Rule30/WatchHeadGauge.lean) excludes every possible
marker start reaching into the active card, including windows
straddling its lower edge. The kernel checks adaptive light cones
with all upper completions. Most schedules can reuse Chip's transfer
certificates. The fast timing card uses a modified schedule retaining
more cells near its end. Windows entirely below this range are ruled
out by the untouched deck invariant.

At positive balance the numerator above is at least 14,430. Each
170-tick gate reduces it by 1,213. All four card entries therefore
have at least 9,457, enough for the cone bound. Append one constant
zero instruction at the end of the program. If no zero has occurred
it launches a low pulse into the timing cards forever. Each such
card increases the numerator by 18,069. This proves silence on the
complete infinite negative orbit.

## A single computed bit controls arbitrarily many later updates

Take n zeros, one, then m zeros, using XOR throughout. The alarm
appears exactly when m ≥ n, first at 668+1351n. For n positive,
the one generated after the isolated input one is at ray −962(n+1)
plus three at tick 683n+668.

Restore this one to zero on a diagnostic copy. After every r of the
remaining instructions, the two balances are n−r and n+r. The two
runs carry their respective bits and intact remaining programs at
the corresponding arrivals. The edit can prevent a first report
668n ticks later when m = n. It suppresses every positive report on
this family.

The comparison is nonregular even on the raw initial cells. Choose
n and m divisible by 15. The [factorization](../../../Rule30/WatchHeadGaugeBits.lean)
splits the actual patch, in descending site order, into a prefix
depending on n alone and a suffix depending on m alone. Any reader
classifying the alarm correctly must be in distinct states after
all these prefixes, because an appropriate common suffix separates
any two of them. No execution result enters the input encoder.

The [native tests](../../../tests/python/watch_head/test_watch_head_gauge.py) include n = m = 45,
first report at tick 61,463, as well as the negative and edited
orbits over finite intervals. The theorem covers all lengths and
the entire infinite future. Ordinary executions never use an edit.

Import `Rule30.WatchHeadGaugeBits`. Principal results under
`Rule30.HeadGauge` are `correct`, `first`, `onOrbit`, `Port.pair`,
`Probe.address`, `Probe.redirect`, `threshold`, `switchTime`,
`motion`, `delay`, `independent` and `nonregular`.
