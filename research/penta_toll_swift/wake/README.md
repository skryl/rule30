# Arithmetic feedback and eastbound storage in Rule 30

Three experiments separate what can be reused at a stationary pair of
sites, what can be sent an arbitrary distance, and what keeps growing
on a single run. After loading the row, every cell evolves by Rule 30.
The replay reads cells and checks identities. It never writes answers
back to the row.

Run these examples from the repository root. The compact example uses
only Python. Build the native helpers for the longer stationary runs.

```sh
python3 -m research penta_toll_swift_wake --compact 1011 --hops 2
make orbit_fast preload_fast
python3 -m research penta_toll_swift_wake --closed 3 --turns 5
python3 -m research penta_toll_swift_wake --closed 4 --turns 4
python3 -m research penta_toll_swift_wake --word 1101
python3 -m research penta_toll_swift_wake --windows 8
python3 -m research penta_toll_swift_wake --turns 3 --depth 14
python3 -m unittest discover -s tests -p 'test_penta_toll_swift_wake.py'
```

## A stationary carry controls a fixed alarm

One turn lasts 69,537 ticks. At the start of each turn the pair
`(q, b)` is at sites 5 and 4. On ticks 1 and 2, site 5 emits NAND and
XOR of the pair. Site 2 emits the carry on tick 1. The same western
background works for all four inputs in each mode.

* In mode 3 the next pair is `(q XOR b, NAND(q,b))`. Both generated
  outputs return to the two sites and become operands for the next
  operation. The value `q + b` advances modulo three. A high carry
  resets the pair to `00` and causes the next alarm.
* In mode 4 the next pair is `(NOT q, q XOR b)`. The value
  `q + 2b` advances modulo four.

In mode 3 a fixed pattern of 39 samples at site −5,590 or an equivalent
fixed spatial pattern detects zero. The first pattern starts at tick
11,235 for `00`, 80,772 for `11`, and 150,309 for `01` or `10`.
Subsequent matches are 208,611 ticks apart. The proof checks all dates,
including those between turns.

See [the stationary transition](../../../Rule30/PentaTollSwiftWakeClosed.lean)
and [the alarm](../../../Rule30/PentaTollSwiftWakeClosedAlarm.lean).
The plain `--turns` example uses a separate
[one-shot NAND followed by alternating storage](../../../Rule30/PentaTollSwiftWakeFire.lean).

## A generated word travels through successive stations

The `--word` example starts from a finite row with zero tails. Each input
digit selects a loader in the initial row. Two turns per digit suffice
to compute the incremented word, least significant bit first. For input
`1101` (eleven), the output is `0011` (twelve). The carry into each
digit is `1110`. The carry out of each digit is `1100`.

For width `n`, successive stations are `D = 2^(139074 n + 7)` sites
and ticks apart. Every bit is sent before any bit of that batch arrives
at the next station. The receiver uses each bit in a gate on the next
tick. A change to just the transmitted bit would change the received
bit and its complement. This sensitivity check is separate from the
untouched orbit. All `2^n` words can be sent. A finite block moving one
site per tick distinguishes them throughout the journey.

The arithmetic replay runs the first station. For the four-bit example
the delay to the next station is `2^556303` ticks. The proof covers all
later stations. See [transmission](../../../Rule30/PentaTollSwiftWakeLineQueue.lean)
and [arithmetic and capacity](../../../Rule30/PentaTollSwiftWakeLineCapacity.lean).

The `--compact` example tests actual repeated receptions with much shorter
delays. It places the literal input at sites −1 through −n beside an
eight-cell packet, leaving both tails blank. Site 5 emits NAND and XOR,
then a stream of `n` consecutive bits starting at tick 6. For each fixed
pair, the map from input words to streams is a bijection. This version
has no incrementer. For `1011` with pair `01`, the stream `1110` arrives
at sites 5, 2,053 and 4,101. The replay advances every tick. See
[the shorter delay](../../../Rule30/PentaTollSwiftWakeCompact.lean) and
[the stream map](../../../Rule30/PentaTollSwiftWakeCompactWords.lean).

## An unbounded register on the stationary counter's orbit

For any finite number of moving digits, all assignments occur arbitrarily
late on a single run, even at zero reports of the three-state counter.
The first two stationary emissions also meet again at tick 248, and
site 252 produces NOR on tick 249. The `--depth` example compares phases
of adjacent digits to locate one-tick gates. See [the meeting of the
outputs](../../../Rule30/PentaTollSwiftWakeJoin.lean), [the gates](../../../Rule30/PentaTollSwiftWakeGate.lean)
and [the simultaneous assignments](../../../Rule30/PentaTollSwiftWakeClosedDigits.lean).

The `--windows` example reads one site per tick. For window `m` set
`s = 64 m (2m + 1)` and read site `s + 5` for `64 (4m + 3)` ticks
starting at tick `s + 1`. The path is independent of input. The first
two raw bits count up modulo four when the input bits differ and down
when they agree. At the second tick of each window, the bit one site
east and the current bit form a binary pair that always counts up.
Higher digits occur at offsets that can depend on the input. See
[the physical control](../../../Rule30/PentaTollSwiftWakeWindowControl.lean)
and [the growing observation windows](../../../Rule30/PentaTollSwiftWakeWindowResult.lean).

The stationary counter has finitely many states. The eastbound stations
reuse the same generated word. The observation windows change sites on
a prescribed schedule. These results leave open whether a higher digit
can redirect a later stationary operation or alarm in a universal program.
