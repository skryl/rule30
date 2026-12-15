# Two consecutive joint-zero decisions

[Rule30.Double.Relay.Family](Rule30/DoubleRelayFamily.lean) gives a
64-tick instruction whose C debit depends on a zero test. Two independent
naturals n and m give phase-zero launches with **B = 30n and C = 16n + 2m**.
The first two B-zero commands run on the same Rule 30 trajectory. The first
gate changes the next C register, which supplies the second gate's input.

All right-hand sides below use the old values. Square brackets denote a
Boolean converted to 0 or 1.

```
A' = (A - 1) mod 16
B' = B - [A ≠ 0]
C' = C - (if B = 0 then [C ≠ 0] else B mod 2)
```

At date 0 the registers are `(0,0,2m)`. Starting 32n commands earlier, the
eleven-site joint detector fires exactly at ticks 2048n and 2048n+64 if
m=0 and never if m>0. At every date, a later C-zero event and 98 cells at
the right edge suffice to recover the ordinary simulated state. The live
decoder also reads the C value at the station from its local wires.

## A one-cell edit decides eventual detection

[Rule30.Double.Relay.Pair](Rule30/DoubleRelayPair.lean) gives the same
instruction on C=1 and C=2, two infinite rows differing only at site 18.
The marker and both zero flags on the initial row are identical. The
first joint test produces 1 in both cases. That debit writes C=0 or C=1,
which makes the second joint test yield 0 or 1.

| Input | First answer at tick 1 | C at tick 64 | Second answer at tick 65 | C at tick 128 | All joint-zero events |
|---|---:|---:|---:|---:|---|
| C=1 | 1 | 0 | 0 | 0 | Tick 64 |
| C=2 | 1 | 1 | 1 | 0 | None |
| C=1, first answer flipped | 0 | 1 | 1 | 0 | None |

In the last row, change **only site 9 of the tick-1 row** and run Rule 30
unaltered forever. This single change suppresses the sole joint-zero
event. It also reverses the second debit. The two C=1 runs end with the
same signed registers and different event histories. `Pair.decisive`
proves the difference in eventual detection. `Pair.response` characterizes
all ticks from the edited or unedited successor.

Write a=0 for the unit input and a=1 for two units. At date -32n the
launch is `(0,30n,16n+1+a)`. The unedited joint event occurs precisely
when a=0 and the elapsed time is 2048n+64. The fixed program and its
terminal clock also work with either answer independently forced.
For levels r and s the three C amounts are `1+a, 1+a-r, 1+a-r-s`, and
the second answer before any edit is `a OR (NOT r)`.

| Sites at date zero | Little-endian packed word |
|---|---|
| -128 through -1 | `1b1eafa5f5d99d5d98ef27d75f2c4344` |
| 0 through 107 | `804e37c831fd28277aaaaaab4a7 + 262144*(1-a)` |
| Above 107 | All zero |

The unit pair uses sites 10 and 18 for nonzero and parity and the XOR
of sites 11 and 56 for the sign of a nonzero value. The same decoder
reads all eight forced comparisons. At tick 128 sites 146, 136 and 72
carry `a`, `a XOR r` and `NOT s` respectively. The final 90 cells
recover the branch on ordinary rows. Before date 0 the moving C tap
is complemented for the unit input, with the correction determined by
this suffix. The upper 28 cells evolve exactly as for the earlier C=2
program. As in the other runs, the B and C debits are read directly
from the controller and station.

## The zero and two-unit pair

The [basic pair](Rule30/DoubleRelay.lean) consists of m=0 and m=1.
For each input bit `a = m`, date 0 means `(A,B,C) = (0,0,2a)`. Date -32n
has `(0,30n,16n+2a)` for any natural n. At dates 0, 1 and 2 the physical
outcomes are as follows.

| Date | Tick | A | B | C for a=0 | C for a=1 | Enabled zero flags for a=0 / a=1 |
|---:|---:|---:|---:|---:|---:|:---|
| 0 | 0 | 0 | 0 | 0 | 2 | both / B |
| 1 | 64 | 15 | 0 | 0 | 1 | both / B |
| 2 | 128 | 14 | -1 | 0 | 0 | C / C |

Both source histories merge at date 2. The initial states with a=1 show
why a mask indexed by A is insufficient even for one history. Dates 0 and
32 have identical phase and B parity, yet their C debits are 1 and 0.
The theorem `not_masked` excludes every fixed 16-bit table of the earlier
[double counter](DOUBLE_COUNTER.md) form.

## Physical circuit

At date 0 the two infinite rows differ at **site 10 only**. In the
following hex words the least significant bit occupies the leftmost
site of each interval.

| Sites | Word |
|---|---|
| -128 through -1 | `4c3e6a65edf35df0829e0e8a532700ae` |
| 0 through 107 | `804e37c831fd28277aaaaaab0a7 + 1024*a` |
| Above 107 | All zero |

The 28-ray upper controller starts at `j = 80 + 64*i` on command date i.
Its phase and B parity are unchanged from the unmasked construction.
B parity is at j+1. B's debit is the OR of the two cells at j+65 and
j+66 after 63 ticks. Away from B zero, the C parity tap is on ray j
at the calibrated phase delay, and B parity is the C debit. At B zero,
the upper controller keeps its C slot even and the actual C parity is
on site 18.

At the station the marker `111001010` on sites 0 through 8 enables two
active-low zero flags at sites 9 and 10. With B zero the next site 9 is
exactly the nonzero bit of C. This happens at ticks 1 and 65. On each of
the three rows at ticks 0, 64 and 128, a single fixed decoder reads
signed C from the same cells, including the diagnostic runs below.

* Site 10 low means zero.
* For a nonzero value, site 18 high selects magnitude 1 and low selects 2.
* The XOR of sites 26 and 32 is the negative sign bit.

For this pair the marker occurs only at ticks 0, 64 and 128 in the
unedited signed trajectory. Starting at date -32n the eleven-site joint detector fires
exactly at ticks 2048n and 2048n+64 if a=0, and never if a=1.

## Causal comparison

The ordinary run has no edits. To test the causal role of either answer,
set just site 9 **after** tick 1 to r or after tick 65 to s, leaving all
other successor cells intact. In every combination the same decoder gives

```
C(0)    = 2a
C(64)   = 2a - r
C(128)  = 2a - r - s
gate at tick 65 before any second edit = [2a - r ≠ 0]
```

For example, on the zero input, overriding only the first answer to 1
gives `0 → -1 → -2`. The ordinary second answer changes from 0 to 1.
The middle marker changes from joint zero to B zero, and the final C
marker disappears. Thus the output controls both a register write and
the following test. Forcing both levels independently gives all eight
experiments, including a case where the second debit is withheld.

The interventions preserve every site at or above 74 on the middle row
and 138 on the terminal row. The same rightmost address and upper port
therefore apply in all comparisons. The terminal row also carries a
separate record of the entire experiment.

| Site at tick 128 | Level |
|---:|:---|
| 138 | NOT a |
| 136 | a XOR r |
| 72 | s XOR (a AND r) |

These three levels distinguish all eight histories. Every comparison
restores the common period-155 left clock at tick 128. No marker occurs
between the three command rows or at any later tick.

## Larger station amounts

For m ≥ 2 keep the positive input head and use
`4c3e6a65edf35df09e093293d9cbc913` on sites -128 through -1.
The two 64-bit halves separate the jobs of the two instructions. The
first half, on sites -64 through -1, stays identical for every m.
The new lower half suppresses the marker at tick 128 since C is still
positive. For all forced levels r and s, the same four local wires now
encode residuals `2, 2-r, 2-r-s`. Adding the constant high amount
`h = 2(m-1)` gives the signed sequence `2m, 2m-r, 2m-r-s`. At date 2,
when the marker is absent, site 10 describes the low residual only.

After date 2 the ordinary state follows the unmasked parity program
from `(14,-1,h)`. Append 64-bit guarded slots below the two live
commands to signal all its later zero events. The high controller is
untouched. If L counts commands from date 2 to the final event and
`u = max(0,m-1)`, the kernel-checked bounds are

```
2u ≤ L ≤ 32(floor(u/8) + 1).
```

For example, m=9 gives C=18 at date 0. The B-zero markers occur at
dates 0 and 1. The three C-zero markers occur at dates 32, 33 and 34.
No other tick carries the marker.

To recover m, the same 98-cell suffix as in the basic pair gives the
bit `[m ≠ 0]`. Read any C-zero date j ≥ 2 from the ordinary trajectory.
Run the **source** parity program from `(14,-1,0)` for j-2 commands.
Its final C is minus the high amount, because the two trajectories have
the same phase and B. On the positive branch m is one plus half that
amount. The zero branch gives m=0 directly. This works for every signed
row, using the signed inverse when a needed marker has passed.
`family_decode` implements this procedure with a bounded search.
The local forced comparisons hold the original high amount fixed.
The subsequent guarded slots are certified on the ordinary trajectories.

## Construction and checks

The 128 command bits were found by searching moving rows. A packed
right strip w updates by `H(w) = w XOR ((w >> 1) OR (w >> 2))`. In
this frame each bit column depends on only itself and the two columns
above it. This permits choosing lower input bits while keeping already
chosen higher columns fixed. The finite verification in
[DoubleRelayCore](Rule30/DoubleRelayCore.lean) checks the resulting
words with kernel reduction. It does not rely on the search.

To prepare any signed date, advance the displayed 236-bit word in the
moving frame by 128 ticks. Append the later slots if needed and attach
the Decade clock below site 0. Use the signed inverse or forward
evolution from this terminal row.
[DoubleRelayRows](Rule30/DoubleRelayRows.lean) proves that the two
preimages at date 0 differ only in the input cell. The unedited rows
have a rightmost one at `107+64*i`. Its absolute address gives the date.
The final 98 cells suffice to recover the input bit even after the
source histories merge. Advance the earlier of this suffix and the
known date-0 suffix to their common date, then compare them. The
rightmost disagreement between histories stays exactly 97 sites below
the edge. At the station the live decoder takes C from its four local
wires, so it also reads the altered register in the comparisons.

The Lean results are in namespace `Rule30.Double.Relay`.

| Statement | Lean declarations |
|---|---|
| Unbounded launches, source transition, mask exclusion | `early`, `advance_state`, `not_masked` |
| One input-cell difference, both physical answers | `independent`, `gates` |
| All eight register outcomes, reuse, separate record | `alternate`, `intervention`, `reuse`, `retained`, `log` |
| Exact silent intervals, final clock and future | `between`, `terminal`, `silent` |
| Both tails, whole-row evolution and controller | `left`, `rightmost`, `forever`, `controller` |
| Ordinary state recovery, history after merging | `recover`, `from_suffix`, `different` |
| Physical debits, parities, all-tick reports | `physical`, `parities`, `track`, `times` |
| Restricted simulation and halting equivalence | `simulation`, `halts` |

The extension in `Rule30.Double.Relay.Family` proves `early`, `step`,
`intervention`, `physical`, `parities`, `track`, `times`, `recover`, `size`,
`halts` and `launch` for all m. Its two-sided simulation includes both
members of the single-cell pair.

The unit pair adds `Pair.independent`, `Pair.control`, `Pair.switch`,
`Pair.alternate`, `Pair.log`, `Pair.response`, `Pair.decisive`,
`Pair.physical`, `Pair.parities`, `Pair.track`, `Pair.times`,
`Pair.recover` and `Pair.halts`.

```sh
lake build Rule30.DoubleRelayFamily Rule30.DoubleRelayPair
python3 double_relay.py 0 --pair --start -1 --commands 4
python3 double_relay.py 9 --start -1 --commands 36
python3 double_relay.py 1 --start -32 --commands 65
python3 double_relay.py 0 --backend python
python3 -m unittest discover -s tests -p test_double_relay.py -v
```

The tests include a separate scalar Rule 30 implementation of all
sixteen intervention cones for the two pairs, a comparison of complete
successive patches plus one left period, and direct sampling of signed
histories. A single continuous sample checks the detector for 1,024 ticks
with and without the edit in `Pair.decisive`.

## Scope

For nonnegative B divisible by 30, the phase-zero launches cover every
even C at least 16(B/30), and C=16(B/30)+1. B reaches zero once for two
consecutive commands. The tests with imposed gate outputs establish
causal dependence, including a changed second test on the zero and unit
inputs. For the larger family they do not establish that a forced
execution can keep using the original later event schedule.
Arbitrary signed operand pairs, a return to another B-zero phase and
a program counter controlled by the branch remain open. This result
does not prove universality.
