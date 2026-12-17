# An unbounded family with one fixed receiving cell

[Relay.localized](../../../Rule30/CompassBellCrestRelaySimulation.lean) proves a
fixed Rule 30 alarm for the table `(1, 1, 01)` with phase 1 marked.
The input is **n ≥ 1 blocks of the form b01 followed by one bit c**.
All n+1 indicated bits are independent. Start the source in phase 0.
Watch for `0011` at sites −2, −1, 0, 1, from tick zero on every
ordinary tick.

Every mark in this family uses a symbol written by the source. At each
length 3n+1, the first mark ranges over all commands `3(n+i)+1` for
`0 ≤ i ≤ n`. Command numbering starts at zero. Exactly one tape at
that length in the family stays unmarked forever. It stays nonempty
and continues producing two-bit writes.

## Encoding

[Relay.code](../../../Rule30/CompassBellCrestRelayMount.lean) uses a 143-cell
left period, a patch starting at site 9 of length `1435+1606n` and a
blank right period. Below site `g = 123+286n`, install the Flare
background with bit index `47+(j−9)` at site j. For
`A(k) = 9+143k`, make just these assignments.

| Site | Raw input symbol |
|---|---|
| A(n)+12 | b₀ |
| A(n+i)+13 for 1 ≤ i < n | bᵢ |
| A(2n)+13 | c |

At g install the eight low-first bits of 176, then zeros except one
isolated one at `1443+1606n`. The isolated one is for recovering
elapsed time in the proof. Either alarm outcome is independent of all
cells from g+8 upwards. No first index, source trajectory, report time
or inverse evolution is used to construct this row.

## Generated symbols

[RelaySource](../../../Rule30/CompassBellCrestRelaySource.lean) groups initial
commands in triples. Block `101` produces `101` and block `001`
produces `01`. The program reads all n initial blocks before reading
c. For b₀ = 1 the first fresh one then reaches phase 1. For b₀ = 0
the next three commands consume `c01`, leaving the products of
b₁ through bₙ₋₁ followed by the product of c. Every `101` at the
front passes a triple of commands without a mark and returns `101`
to the back. The first `01` puts a generated one at phase 1.

Thus choose i = 0 if b₀ = 1. Otherwise choose the first zero in
b₁ through bₙ₋₁, c, indexed from 1. If there is none, n copies of
`101` circulate forever.
[Relay.produced](../../../Rule30/CompassBellCrestRelayWrites.lean) tracks the
actual appendants. At the first mark the queue equals the history of
all writes with exactly 3i symbols dropped. The head at that position
is one. [Relay.range](../../../Rule30/CompassBellCrestRelay.lean) realizes
each possible first mark time and the productive silent case at the
same length.

## Receiving cell and alarm

At any undisturbed period let b and d be the two cells at offsets
12, 13. Their normal values are 0, 1. [RelayCell](../../../Rule30/CompassBellCrestRelayCell.lean)
checks a 48-cell cone. At tick 11 the first four sites of the period
read `0001` in all four cases. At tick 21 the fourth site is high.
At tick 22 these four sites read `0000` exactly when b is high or
d is low. The earliest such period launches a Flare signal.
[RelayWave](../../../Rule30/CompassBellCrestRelayWave.lean) narrows the
possible five-cell words after each 26-tick passage by 13 sites.
The new fourth cell is high one tick before the signal arrives and
low on arrival. In the absence of any discrepancy a protected
terminal blocks all future alarms.

The source comparison uses the same cadence on every tape. Command j
corresponds to tick `286⌊j/3⌋ + 22(j mod 3)`. At every visit
`j = 3k+1` up to and including the first mark, **site 12 at tick
22+286k is the complement of the actual source head**. The cell is
high one tick earlier. A low gives the first stationary alarm 18
ticks later, at `40+286k`. The comparison uses knowledge of the
cadence. The detector receives no such signal.

[Relay.contacts](../../../Rule30/CompassBellCrestRelay.lean) also proves two
interventions, each on a separate evolution from the comparison row.
Forcing site 12 low makes the first alarm 18 ticks later. Forcing
the same cell high prevents the alarm through relative tick 28.
Reactivation at relative tick 29 can happen.

| Input | First marked command | Pin tick | First alarm | First alarm after flipping the pin |
|---|---:|---:|---:|---:|
| `0011011011010` | 25 | 2,310 | 2,328 | 2,339 |
| `0011011011011` | none | 2,310 | never | 2,328 |

[Relay.functional](../../../Rule30/CompassBellCrestRelayUnique.lean) proves
that a live command row determines a unique full source state. An
isolated rightmost one moves right by one cell per tick. Its left
edge and the blank gap distinguish possible input lengths until
the latest possible first alarm. Later, the protected terminal
distinguishes lengths. At equal length and time the rightmost
position lets one undo the local rule from right to left, and the
copied bits determine the input. This uniqueness argument uses the
whole row. It supplies no bounded local decoder for the full tape.

This result has a restricted input language and one fixed program.
[Relay.alias](../../../Rule30/CompassBellCrestRelay.lean) gives an explicit
failure outside the language. `0101` is marked at command 1 and has
the same physical row as the silent tape `0011`. The empty input
gives a silent row.

## Replay

```sh
lake build Rule30.CompassBellCrestRelay
python -m research compass_bell_crest_relay --diagnostic --blocks 0111 --last 0
python -m research compass_bell_crest_relay --diagnostic --all 4
python -m unittest discover -s tests -p test_compass_bell_crest_relay.py
```

The replay first evolves the encoded row and scans the four fixed
sites on every tick. It then checks the pin and first alarm against
a direct cyclic-tag queue, including the generated provenance of each
mark. The optional diagnostic flips only the observed receiving cell.
Use `--backend python` for the integer implementation or build
`orbit_fast` for the native implementation. Finite runs compare
prefixes. Permanent silence and arbitrary length are Lean results.
