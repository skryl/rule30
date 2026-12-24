# Every finite word, followed by any two others

Choose any three binary words of the same length. On **one fixed
Rule 30 orbit**, there are infinitely many times at which the first
word appears on a fixed list of widely separated sites, the second
word one tick later, and the third one tick after that. The sites
follow rays moving right by one cell per tick. Only the length
determines which rays to use.

At the same time the first three operands of the array can perform
any of the [128 triangular gates](TWENTY_THREE_STRIKE_THREE.md).
All triples of words occur alongside each gate. The times can be
enormous. There is no preselection of a gate or a candidate word
by a running program.

## Which sites to read

Install the [activated array](TWENTY_THREE_STRIKE.md) with k = 0.
Even an empty initial data word suffices. Write Xᵢ(t) for the
physical cell t−5−372i. The three gate operands are X₀, X₁ and X₂.
Choose the other sites by this recurrence.

```text
D(i) = 2^(11(34i + 36))
d₀   = 2
dₖ₊₁ = dₖ + 1 + 2D(dₖ)
```

An n-bit word uses X at d₁ through dₙ. The first chosen tile
already has index 3 + 2¹¹⁴⁵. This sufficient bound grows as a
tower of powers of two. It makes no claim of minimality.

## The argument

1. Through tile i the primary bits have a common period D(i).
   The converter supplies this dyadic period. Modulo 46 it is 24.
2. On a fresh tile the primary bit follows a 46-tick pattern,
   complemented if its initial digit is one. All eight three-bit
   strings occur starting at even phases and again at odd phases.
   Adding D(i) steps through the 23 phases of the same parity.
3. Begin with any tick below 7,993 that performs the desired
   operation. To set the next three samples, add at most 22
   periods of the earlier region. The gate, its current operands
   and all previous samples remain unchanged. This new address is
   still fresh even after the last of the extra ticks. Its three
   values can therefore be selected independently.
4. Induct on the number of selected tiles. Finally add any multiple
   of D(dₙ). This proves recurrence, including on the entirely
   blank data array with fixed periodic exteriors.

[Phase table](../../../Rule30/BobbinRelayRailTwentyThreeStrikePhase.lean) ·
[Addresses and time bounds](../../../Rule30/BobbinRelayRailTwentyThreeStrikeSparse.lean) ·
[Simultaneous choices](../../../Rule30/BobbinRelayRailTwentyThreeStrikeWindow.lean)

## Toggle and restore

A stronger version works at common times for **every** input array.
Prescribe the changes relative to the original digits. In particular,
take the first and third change words to be zero and the middle one
to be any mask. The chosen bits then equal their input, undergo the
requested XOR operation and return to their input. Those digits
and the current three control operands can be independent. A
[finite initialization](../../../Rule30/BobbinRelayRailTwentyThreeStrikeRestore.lean)
sets them with identical exterior periods.

The proof establishes which physical transitions the orbit contains.
It does not make a local verifier accept a desired candidate or make
the gate select a distant address. Supplying a time that encodes the
answer to a search would leave that search outside Rule 30.

## How much spacing is needed in practice?

The [replay](bobbin_relay_rail_twenty_three_strike_sparse.py) checks
the modular alignment and separately runs an experiment with three
**neighboring** tiles 3, 4 and 5. With all initial digits zero,
AVX-512 observed every triple of three-bit words. Of the 512
combinations, the last new one starts at tick 81,153. Sampling tile
i with an additional delay 230i gives all 512 by start tick 85,420.
The latter is a different observation. This compact finite example
does not establish coverage at larger widths or alignment with a
given gate.

```sh
make orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_sparse --through 120000
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_strike_sparse
lake build Rule30.BobbinRelayRailTwentyThreeStrikeRestore
```

A [periodic moving scan](TWENTY_THREE_STRIKE_SERIAL.md) sees the same
three words in order on the same orbit.
