# An exact alarm after an unbounded number of writes

The six-rule cyclic tag program below has two inputs at each size.
The two runs read different generated bits at the **same physical
site, command and tick**. They differ on exactly one Rule 30 cell at
that instant. On one branch the queue empties. On the other it runs
forever. A fixed spatial `01` at sites 0 and 1 distinguishes them.

For every positive multiple of seven the **first** `01` is on the
exact tick of the first empty queue. All other sizes also have a
proved detector, with a possible reporting delay.

This is a restricted program and input family. The loader knows a
size class in advance and prepares one contact for that class. The
result does not supply a detector for arbitrary cyclic tag executions.

## Program and generated command

| Phase | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Append on 1 | `111111` | ε | `11` | ε | ε | `01` |

Set `Y = 01`, `k = 6 + 12n` and `F = k + 6n + 2`.
Command indices start at zero.

| Branch | Input | Queue at command k | Action | Outcome |
|---|---|---|---|---|
| Short | `0010 (010000)^(2n)` | `01 Y^(2n)` | Pop 0 | First empty at F |
| Long | Same prefix followed by `10` | `11 Y^(2n)` | Pop 1 and write six ones | Always live |

Phase 2 first appends `11`. Every six-cell block then appends
`Y` through phase 5. At command `k−2` the short branch begins
consuming the generated `11`, appending one more `Y`. The long
branch consumes the extra input `10` without writing. Both queues
now contain generated symbols only. This construction realizes the
exceptional input form required by the [meeting bound](../meet_limit/README.md).

On the short branch, three `Y` pairs consumed over six commands
leave one new `Y`. After n rounds the last pair drains in two
commands. The long branch preserves a one due at phase 0. Whenever
it reads such a one, the six appended ones include another one due
at phase 0.

## A physical switch

Let `A(j,w) = 2^j (2 body(w) + 5)` be the Binary age. Extending
the short input with `10` adds exactly `2^(k+1)` to its initial
age. At command k the difference between the two generated ages is
also `2^(k+1)`. Subtracting initial ages gives identical elapsed
times. One strobe is 384 ordinary Rule 30 ticks.

The reference uses a phase-4 Canal wall and the literal
`1111111101` header. A polarity adjustment depends only on k.
The loader reads the input's literal initial age and obtains n from
`floor((length−4)/12)`. Both branches use the same cut, tick,
station and patch width. The upper rays retain the ordinary moving
execution. The lower half is prepared by the existing Copper inverse
construction. This preparation can differ between initial patches.

At tick T of command k the mounted rows agree **everywhere** except
the rank-`k+1` cell. Its raw state equals the newly read head.
The common receiver accepts zero and blocks one. The moving parse
certifies every command's tape and unique positive duration.
Flipping this single cell at T exchanges the entire future rows
and excludes every parse with the old head. This intervention is
a diagnostic. Both ordinary simulations run without edits.

## Exact timing

Let D be the number of ticks between T and the first empty queue on
the short branch. Use

```
links = max(T+1, floor((D+56)/129))
due   = T + 72 + 129 links
```

The first term ensures freedom from earlier alarms. The second
places the receiver far enough that it cannot report before the
first empty tick. These dates depend only on n. The detector checks
two stationary cells, with no timer or moving probe.

For `n = 7m`, the identity `2^14 ≡ 1 mod 43` gives generated and
empty ages 14 and 33 modulo 43. Since 384 is divisible by three,
`D ≡ 72 mod 129`. For m positive the empty age is at least 256
times the generated age, so the second term controls placement.
Consequently the first report is precisely the first empty tick.

## Verification

| Lean module | Main results |
|---|---|
| [March](../../../Rule30/CopperGuardMarch.lean) and [Live](../../../Rule30/CopperGuardMarchLive.lean) | Repeated writes, generated tapes, exact drain and perpetual liveness |
| [Sync](../../../Rule30/CopperGuardMarchSync.lean), [Board](../../../Rule30/CopperGuardMarchBoard.lean) and [Contact](../../../Rule30/CopperGuardMarchContact.lean) | Shared tick and ray, full-row difference, loaded clock, exact parsing and rejection after editing |
| [Schedule](../../../Rule30/CopperGuardMarchSchedule.lean), [Alarm](../../../Rule30/CopperGuardMarchAlarm.lean) and [Encoding](../../../Rule30/CopperGuardMarchEncoding.lean) | First `01` or perpetual silence, clock failure, single-cell veto and ignition, fixed exteriors |
| [Exact](../../../Rule30/CopperGuardMarchExact.lean) and [Result](../../../Rule30/CopperGuardMarchResult.lean) | Exact coincidence for positive multiples of seven, simulation and detector equivalence |

```sh
lake build Rule30.CopperGuardMarchResult
python3 -m unittest discover -s tests -p 'test_copper_guard_march.py'
c++ -O3 -std=c++17 -march=native native/copper_guard_march.cpp -o /tmp/march
python3 -m research copper_guard_march --native /tmp/march
```

The native replay advances both entire retained moving suffixes on
every tick. There is no period reduction. At n=0 it reaches command
6 at tick 352,128 on ray −26. A separate AVX-512 orbit replay
confirmed that case. At n=1 it reaches command 18 at tick
21,590,675,328 on ray −53. Here the initial tap is the complement
of its value at contact. The independent finite detector replay
rewinds 96 ticks and uses two downstream links, with first alarm at
offset 330 or no alarm through that point. The physical mount,
full relay distance, all sizes and infinite silence are Lean results.
