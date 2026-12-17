# A moving binary register with a carry

Two literal input bits set a register to one of four states.
Every 30 ticks the register adds one modulo four, its two digits
move twelve sites to the left, and a physical unary counter loses
one unit. A separate count on the left determines when to read the
two digits. A 64-tick command then computes **any Boolean function
of the two current digits** and hands the answer to an ordinary
[NAND program](../store/README.md). The same detector watches sites 0
and 1 for the first 01 throughout the computation.

```sh
python3 -m research watch_quarter 8
python3 -m research watch_quarter 8 --change 2
python3 -m research watch_quarter 102 --gate 6 0 0 --ops '1?0-1?'
```

In the first run the digits encode 2 at tick 120. They visit 3, 0,
1 and 2 twice. Gate 12 reads the high digit. Its answer reaches site
2 at tick 424 and the detector reports at 425. The second command
compares against a run with one cell changed at tick 180. The high
digit then arrives as 0 and the detector stays silent forever.
In the third run, 102 additions take 3 to 1. XOR loads 1 and the
continuation reports at tick 3745.

## The row

Use the twelve-bit blocks and the compiled period-155 controller of
[Watch Far](../far/README.md). All opcodes, counts and inputs share the
same left and right tails, including their phases. Write `d` for the
right count and `r` for the left count. Both are nonnegative. At site
1 begin `d+4` copies of the twelve-bit integer 1992, low bit first.
The following payload is

```python
0x1E71D966AF4341D5 | (a << 1) | (b << 18) | (extra << 117)
```

Only sites `50+12*d` and `67+12*d` depend on the operands `a` and
`b`. The arbitrary upper suffix `extra` is a nonnegative integer.
For gate `g` and continuation `ops` the initial left half comes from
`commands(g,r,ops)` in [watch_quarter.py](watch_quarter.py). It is
independent of both input values and the right count. Four crossings
produce the pair `u = NOT a`, `v = (a == b)`.

At tick `120+30*j`, for `0 ≤ j ≤ min(d,r)`, put `k = d-j`. The
register occupies two actual sites.

| Site | Meaning |
| --- | --- |
| `4+12*k` | Low digit `u` |
| `29+12*k` | High digit `v` |

The next crossing writes `NOT u` to the low digit and `v XOR u`
to the high digit. Thus the old low digit supplies the carry. At
each crossing the low 45 payload bits are determined by these two
digits. Every higher bit is free.

| Condition | Exact outcome |
| --- | --- |
| `d < r` | First report at `30*d+120` |
| `d > r` | First report at `30*r+121` |
| `d = r` | At `30*d+184`, site 2 receives bit `u+2*v` of `g` |

On equality the gate uses the two digits **after** the additions.
The accumulator can immediately run any sequence of `0`, `1` for
NAND, `?` for a conditional exit, and `-` for a clear. A final test
follows. A taken test at instruction index `i` reports at
`30*d+185+100*i`. If none succeeds the detector stays silent forever.

## How a single change can divert the result

For any `0 ≤ j ≤ d-5` with equal counts, compare against a second
run where a single cell is switched at tick `120+30*j`. Use the
current digits to choose the offset from `1+12*(d-j)`.

| `u+2*v` | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| Offset | 7 | 24 | 9 | 26 |

Within five crossings both words recover the invariant with the
same low digit and opposite high digits. This difference persists
through every remaining addition. Gate 12 and a final test always
give opposite outcomes on the two orbits. The ordinary computation
contains no intervention.

## Proofs and limits

Import `Rule30.WatchQuarterCode`. The theorems are in
`Rule30.Watched.Control.Twelve.Quarter`.

* [WatchQuarter](../../../Rule30/WatchQuarter.lean) proves the 45-bit
  invariant. [WatchRotation](../../../Rule30/WatchRotation.lean) proves
  `increment` and `sum` on the autonomous period-12 countdown.
* [WatchTrim](../../../Rule30/WatchTrim.lean) tracks at most three possible
  low words. If adding a new unknown bit creates too many branches,
  the bound discards the highest tracked bit.
  [WatchSelector](../../../Rule30/WatchSelector.lean) verifies all 64
  combinations of digits and commands by this method.
* [WatchRespond](../../../Rule30/WatchRespond.lean) proves `use`, including
  the next NAND and the remaining commands.
  [WatchPair](../../../Rule30/WatchPair.lean) proves the two input sites, the
  acquired pair and the full time classification `Pair.schedule`.
* [WatchImpulse](../../../Rule30/WatchImpulse.lean) and
  [WatchDivert](../../../Rule30/WatchDivert.lean) prove the recovery and
  `decisive` for every choice of earlier and later distances.
  [WatchQuarterCode](../../../Rule30/WatchQuarterCode.lean) provides the
  finite patch and fixed phases.

The gate can act on a carry after arbitrarily many additions. Each
finite row still has an initially specified count and one such gate
release. The construction does not replenish the count or simulate
an unbounded sequence of programmable two-bit gates.
