# A physical zero branch with two concurrent counts

A [timing balance](../gauge/README.md) now selects a fresh Boolean
computation. A four-cell adapter turns its zero test into the next
instruction's control bit in **one Rule 30 tick**. The old count
remains readable while the new instruction executes. A second count
can start and drain completely before the first one finishes.

An arbitrary finite number of these comparisons can be compiled
together. Each uses a fresh part of the initial row. The old count
drains once and its entire value has no general route back into a
later calculation. Reusing the counts and controller indefinitely
remains open. This is a control operation, with no new assertion of
a halt detector or Turing universality.

## A reproducible overlap

```sh
make orbit_fast preload_fast
python3 -m research watch_head_fork 138 138 1
python3 -m research watch_head_fork 138 0 1
python3 -m research watch_head_fork 4 3 1 --toggle 0
python3 -m unittest discover -s tests -p 'test_watch_head_fork.py'
```

The arguments are the first stage radius n, its count k (0 through n)
and the second stage radius m. The first stage XORs 2n+1 data bits,
all zero except one at index n+k, starting with a zero control.
Every such input ends with a high Boolean result. The first zero
flag instead depends on the position of the one.

The second stage ANDs that flag with a data bit (default 1), holds
the result through m instructions and then issues m low results.
Its count is zero if the AND succeeds and m+1 otherwise. For m>0
its final Boolean result is always low. A terminal XOR with one uses
the second zero flag.

On the first command these events occur in one unmodified orbit.

| Stage | Test bit written at tick | Physical site | Count | Zero flag | Last countdown write |
|---|---:|---:|---:|---:|---:|
| XOR comparison | 187,107 | −79,368 | 138 | 0 | 189,177 |
| AND and resets | 189,127 | −80,238 | 2 | 0 | 189,157 |

The second countdown ends 20 ticks before the first one. The final
XOR produces 1. Moving the single true operand to the middle, with
all lower initial cells unchanged, makes both counts zero and the
final XOR produces 0. The third command requests a **diagnostic
intervention** in a separate run, flipping just the first zero flag
immediately after it is written. Ordinary operation needs no edits.

## What controls what

Ray j at time t is physical site j+t. A [Chip](../chip/README.md)
instruction produces one Boolean result and uses 962 rays. A low
result costs 683 ticks and a high one costs 668. Start with balance
one, increment on each low and decrement on each high. With 2n+1
instructions and h high results, the final balance is 2k where
k = n+1−h. Only this final balance must be nonnegative.

If the stage starts at ray j and time zero, set

```text
K = j − 962(2n+1)
T = 668 + 1351n.
```

The old pulse arrives at K at time T+15k. Before that, the effective
two-bit boundary driving the lower rays follows the same period-15
sequence for every input. At time T the pair K,K+1 is 00 if k>0
and 01 if k=0. A common preimage puts 1100 at K−4 through K−1 at
time T in either case. One tick produces the live marker `010z1`
at K−4 through K with z = [k=0]. Its literal control is at K−1.
The entire new tape is ready below the marker at that instant.

The new pulse obeys the standard Chip invariant, even though the
old pulse may still be far away. In particular, if the next job has
table f and data d, then after 510 more ticks its literal output is
bit z+2d of f. Its total execution time is selected by that output.
Replacing z by a chosen value in a separate copy substitutes that
value in the following computation.

## What survives

For every r from 0 through k, let t = T+15r, p = r mod 2 and
v = [r=k]. Rule 30 gives the following cells on the **same orbit**.

| Time | Ray | Bit |
|---|---|---|
| t | K−6 | p |
| t+1 | K−1 | v, inside the marker `010v1` |
| t+5 | K−9 | p |
| t+5 | K−7 | p OR (NOT v) |
| t+6 | K−9 | (NOT p) AND (NOT v) |

Thus the initial k can be read by counting successive low writes
before the first high. The final response at K−7 gives its parity.
One-site substitution lemmas also check the two local dependencies
from K−1 to K−7 and then to K−9. Only r=0 has a guaranteed fresh
instruction deck. Later markers in this table run in its wake.

The next comparison can have any radius m. The first zero flag
can control any two-input truth table, whose outcome sets the next
count to 0 or m+1. For k ≥ 46+92m, the last local response of the
second count occurs before the first count emits its high write.
This covers arbitrarily large simultaneous counts.

## Construction and verification

The continuation is compiled backwards through the known common
drive and the last guard tick. This prepares an initial row. After
launch, ordinary Rule 30 runs on that row alone. All stages with
equal radius and equal continuation have identical prepared cells
below K, independent of data, opcodes and input selector. Changing
only the initial selector changes exactly one initial site.

The left exterior has period 3,495, the right exterior is zero. A
16-cell synchronization lemma for the inverse scan on each phase
of a blank clock card bounds the needed preimage. The Python
compiler can omit additional whole periods. It certifies a cut by
matching at least twice as many low rays as there are inverse
ticks against the earlier periodic tail. This covers every later
dependency cone of an omitted ray. The replay checks all instruction
outputs, stage entries, countdown writes, local responses and a
period of the terminal tape with a single forward orbit.

| Lean module | Main result |
|---|---|
| [Fork](../../../Rule30/WatchHeadFork.lean) | Single tick from the upper pair and guard to a fresh marker |
| [Record](../../../Rule30/WatchHeadForkRecord.lean), [Read](../../../Rule30/WatchHeadForkRead.lean) | Repeated writes, parity and local intervention tests |
| [Preload](../../../Rule30/WatchHeadForkPreload.lean), [Stage](../../../Rule30/WatchHeadForkStage.lean) | Common lower preparation and arrival arithmetic |
| [Use](../../../Rule30/WatchHeadForkUse.lean), [Program](../../../Rule30/WatchHeadForkProgram.lean) | Next instruction, later responses and arbitrary finite composition |
| [Tail](../../../Rule30/WatchHeadForkTail.lean), [Install](../../../Rule30/WatchHeadForkInstall.lean) | Effective fixed-background encoding |
| [Feedback](../../../Rule30/WatchHeadForkFeedback.lean), [Parallel](../../../Rule30/WatchHeadForkParallel.lean) | Input family, lower independence, conditional second count and overlap |
| [Compiler](../../../Rule30/WatchHeadForkCompiler.lean) | Arbitrary finite cascades through physical timing tests |
