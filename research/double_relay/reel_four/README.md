# A four-site Rule 110 ring in five Rule 30 ticks

[Open the interactive run at tick 15](https://rule30.computer/#circuits?demo=growth&mode=ring110&t=15)

Four logical sites A B C D have **periodic boundaries**. The update is

```
R(D,A,B)   R(A,B,C)   R(B,C,D)   R(C,D,A)
```

where R is Rule 110. All sixteen starting words work for arbitrarily
many turns on one fixed western background. Each turn moves three
sites west. This is a different boundary condition from the
[three-cell strip](../reel_three/README.md).

## Start and read

Place a 16-bit packet at sites 0 through 15, low bit first. In binary
ABCD index order its value is

```
28369   7202  20058  11313  28875   2139  21073  16081
61190  41041  50567  40145  61569  48849  56529  34433
```

Site −1 is 1. Sites −2, −3, … repeat `01011110000110` in that
outward order. All sites from 16 eastward are free. Evolve Rule 30
without further writes. On turn k put T = 5k and J = −3k.

| Digit | Tick | Site | Read |
| --- | ---: | ---: | --- |
| A | T | J + 15 | Cell |
| B | T + 1 | J + 13 | Complement |
| C | T + 1 | J + 14 | Cell |
| D | T | J + 14 | Complement |

The four adjacent cells at J + 12 through J + 15 at T already give a
bijective representation. Let V = C XOR (¬D OR A). Their values are

```
¬B XOR (V OR ¬D)     V     ¬D     A
```

All sixteen adjacent patterns occur. The twelve auxiliary cells are
also part of the initial code. No single packet cell in either polarity
uniformly contains any of the four next digits across all sixteen starts.

## Regeneration

The eight sites J − 8 through J − 1 hold 175, low bit first. Five
steps regenerate both the entire packet and the full western half-row
relative to J − 3. These claims hold for all four choices of the two
additional eastern sites in the cone. No written digit has to be read
and reinserted by the observer.

One way to find the code is to tabulate the map on 16-bit packets under
that eight-site command, dropping any transition that depends on the
two eastern sites. Embed the Rule 110 ring transition graph by matching
its two cycles of length two and its fixed point first, then matching
their predecessors. Retain a possible observation site, time and polarity
for each digit as long as it works on every packet matched so far.
The table above is a certificate. Verification uses no search.

## Single-cell experiments

After two turns every input is in the table below. A pulse changes
just the cell at T + 1, J + 13, the reading for B. Keep the same
western supply and run four more ticks.

| Current | Ordinary successor | Successor after pulse |
| --- | --- | --- |
| 0000 | 0000 | 0111 |
| 0111 | 1101 | 0000 |
| 1101 | 0111 | 0000 |
| 1011 | 1110 | 1011 |
| 1110 | 1011 | 1110 |

The pulse takes place inside a turn. Its outcome need not equal
changing logical B in a fresh code and running Rule 110. Each resulting
packet is again canonical, so the test repeats. A pulse can stop and
restart the first cycle. In the second cycle it delays the phase.

**One such edit reverses the raw D contact on every later visit**,
including when both experiments share any schedule of later pulses.
On the first three rows D changes exactly on a pulse. On the last two
it changes exactly when no pulse occurs. Each group stays closed. This
also gives a prescribed D trace with externally chosen pulses.

A separate canonical edit at T reverses the phase in either cycle.
Toggle J + 15 on 0111 or 1101, or J + 14 on 1011 or 1110. This
changes a pair of logical digits by changing one physical site.
Entire code substitutions work at any visit.

## Verification

```sh
lake build Rule30.DoubleRelayReelFourPin
python3 -m unittest discover -s tests -p 'test_double_relay_reel_four.py'
python3 -m research double_relay_reel_four 0001 -n 10
python3 -m research double_relay_reel_four 0001 -n 10 --pulse 2 --pulse 5 --flip 6
```

The second replay goes to 0000 on visit 3, restarts at 0111 on visit
6 and reverses phase there.

* [Four](../../../Rule30/DoubleRelayReelFour.lean) proves the local bijection,
  west regeneration, absolute samples and autonomous `Live.feedback`.
* [FourWrite](../../../Rule30/DoubleRelayReelFourWrite.lean) proves arbitrary
  packet substitutions, canonical phase changes and `Live.trigger`.
* [FourPin](../../../Rule30/DoubleRelayReelFourPin.lean) proves entry by turn
  two, `Live.single`, `Live.persistent`, external control and `noCopy`.

The ring has four digits at all times. Its undisturbed dynamics reach
a fixed point or a two-cycle within two turns. Repeated external edits
demonstrate causal control. The construction gives no autonomous
controller for those edits and no extension to arbitrary ring sizes.
