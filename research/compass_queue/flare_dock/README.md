# Testing the first generated Cascade mark after two passes

The [Cascade](../flare_cascade/README.md) example distinguishes
a perpetual writer from a word whose first mark occurs after two
full passes. Its three-bit physical test is at tick 22. Here the
stationary alarm is controlled by the **live generated head at
that later marked command**. On the silent trajectory the Queue
continues productive operation indefinitely.

The new test uses a scheduled inverse strip. Each pair shares the
physical sampling site and the source command index. The members
have **different initial strips and different elapsed times**.
At those two launch times, the two entire ordinary Rule 30 rows
differ only in the cell holding the generated head.

## Source family

Use the table (100, 1, ε), marking a one in phase two. Write
A for 100 and let `slots(u)` replace each bit a by a00. For
every suffix u with at least two ones, test the inputs

    1 b 0 slots(u)

where b is zero or one. Put s equal to the number of ones in u
and N equal to the total input length. The tested source index is

    k = N + 3s + 11.

It is independent of b. The dense case u = 1ⁿ has k = 6n + 14,
exactly the [original Cascade pair](../flare_cascade/README.md).
The sparse positions may be arbitrary.

| Stage | b = 0 | b = 1 |
| --- | --- | --- |
| After N commands | A^(s+1) | A 1 A^s |
| Next pass | Repeats every three commands | A A 1^s at phase one after 3s+4 commands |
| Tape at step k | 0 A^(s+1) | 1^(s+2) |
| Phase-two head at k | Zero | One, the first mark |
| Later source behavior | Continues writing A | Already marked |

The second pass alone contains s explicit unmarked writes on
each branch. They occur at N+3+3j on the zero branch and N+4+3j
on the one branch for 0 ≤ j < s. The raw header supplies 100
and 1 respectively. Both the loaded clock's complete parse and
its actual positive command duration are verified. Every earlier
physical tick is free of the key and the fixed alarm.

## Geometry and timing

The normalized construction in `Flare.Dock` applies to any table
with a proved live source prefix and a supplied elapsed duration.
At fixed input length N and prescribed index k, let P be the
period of the canonical raw clock and d the appendant width upper
bound. Use the common upper bound M on physical time and place
the key as follows.

    M = P * 2^(3k + 3(N + d*k))
    pin = 159 + 104 M
    flight = 315 + 208 M

For the scheduled Cascade family P = 16 and d = 3. For input w
and its displayed tape v at step k the exact launch time is

    t = 16 * (launch(3k,v) - launch(0,w)).

The actual duration uses b through both w and v. In particular
the closed setup formula uses the residual tape, so this
construction cannot be used to discover an unknown mark time.
The zero branch always takes longer to reach k. The initial
[Focus](../flare_focus/README.md) patch is moved east by
104(M − t), a multiple of 13. This preserves all raw taps and
commands. The detector stays fixed at sites −2 through 1, where
it checks 0011 at every ordinary tick.

* On b = 1 the first hit is at t + flight.
* On b = 0 no hit ever occurs.
* In separate experiments, flipping just the cell at pin on each
  branch's own launch row exchanges the two outcomes. The newly
  positive row reaches its first hit exactly flight ticks later.

No intervention takes place on either ordinary trajectory. The
clock on each branch certifies that branch's full source tape.
The two tapes at step k differ in length. A single reader is not
claimed to parse both continuations.

## All inputs and the information lost at contact

A single finite-patch encoding uses period 143 to the west and
zero to the east. It selects the two-pass test precisely on the
displayed family. The choice uses syntax and suffix weight and
is unchanged by toggling the second bit. Other words use the
existing Cascade circuit. The resulting simulation and halt
equivalence cover every finite input, including the empty word.

For a fixed table, input length and tested index, the normalized
installation has **only two possible entire arrival rows**. The
lower half-line is the same key and wall. Above the pin the
upper ray loses every distinction beyond the tested head by
dyadic periodicity. A zero head and an empty tape even give the
same row. This explains why the external clock's calibration
matters.

A small counterexample uses the table (1, ε), mark one, and
tests source step one. Input 00 at tick 6 and input 10 at tick
770 have identical infinite rows. Both physical answers are
silent. The moving readers recover 0 and 01. The first source
never marks, and the second marks at step three. No predicate
on the future physical rows can distinguish these histories
once the two step-one launches are aligned. In fact 10 reaches
the initial row for 00 at tick 764. The proof uses the blank
right exteriors and persistence of a rightmost disagreement.
Any fixed detector that stays dark on 00 and distinguishes 10
must fire before tick 764. This limitation applies to this
installation.

The same observation extends to every normalized installation
with a common table, input length and selected index. Histories
with equal tested heads are nested time shifts. The longer wait
reaches the shorter wait's initial row exactly after the
difference in durations.

In the first pass a stronger obstruction holds even for the
original [Focus](../flare_focus/README.md) installation.
For any fixed clock and table, the complete initial row for
`u b v` sampled at the end of u depends only on u, b and the
length of v. The proof uses the shared right exterior and a
rightmost disagreement. For example, choose the table (1, ε)
and sample step one on 000 and 001. The two initial Rule 30
rows are identical. Only 001 ever marks. Even a predicate on
the entire physical trajectory cannot distinguish that answer.
An external observer furnished with the input age can still do so.

## Verification

Import `Rule30.CompassQueueFlareCascadeDockPair` and
`Rule30.CompassQueueFlareDockLoss`. The common namespace
prefix is `Rule30.Rotor.Front.Pair.Compass.Queue.Flare`.

* `Dock` proves `entire`, `physical`, `exchange`, `shared`,
  `prior`, `read` and `answer` for the general schedule.
* `Dock.Collision` proves `identical`, `overlap`, `conflict`, `deadline`
  and `incompatible` for the indistinguishable rows.
* `Dock.collapse`, `prefixes` and `ignored` give the time-shift
  relation. `Dock.Loss.identical` and `impossible` prove the loss
  of suffix information in the original Focus method.
* `Cascade.Docked` proves `ending`, `path`, `timing`, `read`,
  `writes`, `guarded`, `continuous`, `foreverMoves`, `separate`,
  `sameGeometry`, `pair` and `dense` for the two-pass family.
  The combined encoding is covered by `normal`, `fallback`,
  `init`, `correct`, `observer` and `empty`.

    python -m unittest discover -s tests -p test_compass_queue_flare_dock.py
    python -m research compass_queue_flare_dock 11
    python -m research compass_queue_flare_dock 11 --flight

The small cases replay actual Rule 30 contact rows. The optional
flight checks every tick through the predicted arrival for both
one-bit inputs and both diagnostic edits. Use the native
`orbit_fast` executable for this. The large Cascade examples
check source histories and schedule arithmetic only. Even for
u = 11 the earlier launch takes over 10^28 ordinary ticks.
The physical and infinite-time assertions rely on Lean.
