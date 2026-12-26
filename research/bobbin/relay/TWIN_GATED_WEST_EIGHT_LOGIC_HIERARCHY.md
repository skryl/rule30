# Arithmetic from the WestEight autonomous cycle

The [latch](TWIN_GATED_WEST_EIGHT_LOGIC_LATCH.md) runs the same sixteen
commands on every visit. A positive input site is a raw cell containing
one input bit. All other initial cells are independent of that bit.
The first construction adds three such bits within 656 ticks. A second
construction lets an incoming carry and two operands control a new
operation with an independent fourth input. The same controller also
adds three much more distant bits, and the addition recurs at provably
unbounded dates.

All registers here are physical moving cells. The dates and sites in
the tables are external observations. There is no intrinsic halt signal.

## A short full adder

Begin the western controller at phase 14 so the first two commands are
36. For an eastern initial word `w`, the launch is `pre w`. Let `x[k]`
be the bit at tick `16+128k`, site `1−16k`. At tick `64+128k` the old
value occupies site `−8−16k`. The bits at sites `−16k` and `3−16k` on
that same tick are the two operand pins. Write `D[k]` for their OR.
The [physical update](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerial.lean)
for every visit is

~~~text
x[k+1] = ¬x[k] ∧ D[k].
~~~

The result first appears at tick `80+128k`, site `−5−16k`. It is
restored to the register, then fed to the next gate.

Choose positive sites 2, 4, 23 with inputs `u,v,f`. For arbitrary
natural `z` use

~~~text
w = 5197710937819394 + 4u + 16v + 2^23 f + 2^600 z.
~~~

[Lean checks the projection and both pins](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerialAdd.lean)
with the entire continuation from site 600 left free. Let `C` be the
majority of the inputs and `S` their parity. The
[register trajectory](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerialRun.lean)
follows from the generated disjunctions.

| k | Tick | Site | Register `x[k]` | Generated `D[k]` |
|---|---:|---:|---|---|
| 0 | 16 | 1 | `u ∧ v` | `(u ∨ v) ∧ f` |
| 1 | 144 | −15 | `(u ⊕ v) ∧ f` | `¬(u ∧ v)` |
| 2 | 272 | −31 | `¬C` | `C` |
| 3 | 400 | −47 | `C` | `¬(u ∨ v ∨ f)` |
| 4 | 528 | −63 | `¬(u ∨ v ∨ f)` | `S` |
| 5 | 656 | −79 | `S` | |

Thus `x[5] + 2 x[3] = u+v+f`. The first two masked operations give
`¬C`. Both reported output bits subsequently reach the gate contact,
at ticks 448 and 704 respectively.

## Incoming carry and a fresh operation

Take four independent positive inputs `x,u,v,g`. Place `x,u,v` at
sites 2, 25, 26. Place copies of `g` at 39, 46 and 47. The
[launch and gate proof](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerialRipple.lean)
allows an arbitrary continuation from site 300.

~~~text
w = 592754626791698 + 4x + 2^25 u + 2^26 v + 385·2^39 g + 2^300 z.
x[0] = x
D[0] = u ∨ v
D[1] = ¬(u ∧ v)
D[2] = g
~~~

Write `c = ¬x` for the incoming carry and `c'` for the majority of
`c,u,v`. The first register update computes `c ∧ (u ∨ v)`. The second
writes `¬c'`. At the third operation the disjunction is exactly `g`
for all earlier inputs, giving `x[3] = c' ∧ g`. This is the carry out
of adding `u + 2g`, `v` and `c`.

[The arithmetic induction](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerialCarry.lean)
has two versions. If the generated disjunctions continue to give OR
and NAND for pairs of digits, each pair of visits advances a binary
carry. For every run, arbitrary consecutive disjunctions `D,E` also
admit an accounting identity for the derived digit pair
`(D ∨ ¬E, ¬E)`. The low bits in this identity are algebraic readings.
The derived streams can depend on the old carry and on one another.
There is no general encoder here for arbitrarily many chosen digits.

## A distant full adder

Start at phase zero, with no preliminary pair. The register at visit
`k` is at tick `128k`, site `3−16k`. Use the eastern word

~~~text
w = 805041854 + 2^1079 d + 2^1084 e + 2^2218 f.
~~~

[Only those three cells vary](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchThird.lean).
The [first two digits](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchThirdRun.lean)
produce their product and XOR at visits 49 and 52. At visit 141 the
register contains `¬(d ∧ e)`. The operand pins are `d ∧ e ∧ ¬f` and
`d ∧ ¬e ∧ f`. When `d=e=1`, the first pin is `¬f` and the second is
zero. This is a conditional use of `f`. Earlier pins can already have
responded to it.

The [full adder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchFull.lean)
continues on the same orbit.

| Register visit | Tick | Site | Value |
|---:|---:|---:|---|
| 142 | 18176 | −2269 | `d ∧ e ∧ ¬f` |
| 187 | 23936 | −2989 | `d ∧ e ∧ f` |
| 212 | 27136 | −3389 | `d ⊕ e ⊕ f` |
| 244 | 31232 | −3901 | majority of `d,e,f` |

## Exact simultaneous returns

The eastern background is blank. A finite prefix of the rays moving
east at speed one is therefore periodic from the start, with a
[power of two](../../../Rule30/Pulse.lean) sufficient for return.
On one launch whose eastern word is below `2^n`, choose any positive
initial window length `h` and define

~~~text
k[0] = 0
P(k) = 2^(n + 144·(2k+h))
k[j+1] = k[j] + P(k[j]).
~~~

At every date `m = k[j] + r·P(k[j])`, the
[return law](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchArchive.lean)
restores the earlier windows together. For each `i ≤ j`, the run
starting at tick `128m`, position `3+128m−144k[i]`, repeats the
`k[i]+h` operations originally starting at visit `k[i]`. Their
initial dependency intervals are pairwise disjoint. The
[simultaneous gate theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchArchiveRun.lean)
includes the transfer from each result to the following gate. The
original head also continues. At `r=0` it supplies the last window.

With `n=2219` and `h=245`, the first window
[adds the same three inputs again](../../../Rule30/BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchArchiveFull.lean)
at all these dates. This argument requires no extra launch data.
The delays are enormous and the windows can be correlated. These
returns do not give independently programmable new inputs or a path
back to the western controller. Universality remains open.

## Reproduction

~~~sh
make orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_logic_serial
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_west_eight_logic_hierarchy
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_logic_serial --backend avx512
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_logic_hierarchy --backend avx512
~~~

The same two replay commands accept `--backend avx2`. The serial
checks compare every growing register with a raw replay, with a
nonzero upper continuation. The distant replay checks the gate
contacts and restored markers through visit 244. The infinite returns
are proved in Lean without numerically replaying their delays.
