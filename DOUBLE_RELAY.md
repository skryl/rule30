# Two consecutive joint-zero decisions

[Rule30.Double.Relay](Rule30/DoubleRelay.lean) gives a 64-tick two-counter
instruction whose C debit can depend on a zero test. One fixed program
works for two families of signed launch states. Its first two B-zero
commands run on the same Rule 30 trajectory. The first gate changes the
next C register, which supplies the input to the second gate.

All right-hand sides below use the old values. Square brackets denote a
Boolean converted to 0 or 1.

```
A' = (A - 1) mod 16
B' = B - [A ≠ 0]
C' = C - (if B = 0 then [C ≠ 0] else B mod 2)
```

For each input bit `a`, date 0 means `(A,B,C) = (0,0,2a)`. Date -32n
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

The marker occurs only at ticks 0, 64 and 128 in the unedited signed
trajectory. Starting at date -32n the eleven-site joint detector fires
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

## Construction and checks

The 128 command bits were found by searching moving rows. A packed
right strip w updates by `H(w) = w XOR ((w >> 1) OR (w >> 2))`. In
this frame each bit column depends on only itself and the two columns
above it. This permits choosing lower input bits while keeping already
chosen higher columns fixed. The finite verification in
[DoubleRelayCore](Rule30/DoubleRelayCore.lean) checks the resulting
words with kernel reduction. It does not rely on the search.

To prepare any signed date, advance the displayed 236-bit word in the
moving frame by 128 ticks and attach the Decade clock below site 0.
Use the signed inverse or forward evolution from this terminal row.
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

```sh
lake build Rule30.DoubleRelay
python3 double_relay.py 1 --start -32 --commands 65
python3 double_relay.py 0 --backend python
python3 -m unittest discover -s tests -p test_double_relay.py -v
```

The tests include a separate scalar Rule 30 implementation of all eight
intervention cones, a comparison of complete successive patches plus one
left period, and direct sampling of both signed histories.

## Scope

The two inputs have correlated counter magnitudes. B reaches zero once
for two consecutive commands. The full source relation covers those two
signed histories, and the diagnostic overrides establish local causal
dependence only. A construction for arbitrary independent B and C, a
return to a later B-zero phase and a program counter controlled by the
branch remain open. This result does not prove universality.
