# Unconditional return from a physical Pitch selector

[Pitch](../../penta/pitch/README.md) copies a lamp only at selected addresses. Here
the **western commands do the selection**. A return line copies one
raw lamp every 195 ticks, including every zero. A second lamp at the
same moving site gives the report stream. Both samples have fixed
offsets in every group, even during startup and the closing update.

The controller is an ordinary Rule 30 construction. Closing the loop
still requires **one external return line**. The line supplies a bit
at a moving site, and the observer moves too. These are separate gaps
in a proof of intrinsic universality.

## Coordinates and state

Use the [programmable two-bit register](../pitch_logic/README.md). At the
start of a slot the two lanes at −1 and +2 contain 0 and the phase q.
Set the first to the arriving bit b. In local coordinates each block
takes 39 ticks and moves 18 sites west. At global group g, sample

| Value | Tick | Site |
|---|---:|---:|
| Report | 195g + 86 | −90g − 37 |
| Data | 195g + 164 | −90g − 73 |

There are D = 20R groups per slot. This costs five times the original
Pitch slot duration. Each old block maps to one whole group. With N
initial bits, the sample at group g returns to slot N+g at tick
195D(N+g), site −90D(N+g)−1. Every slot gets exactly one bit. There is
no dependence of this address on the token, the phase or the lamp.
For N positive this address is strictly later than the data sample.

## Compiling the taps

A slot with n queries takes n+6 groups. The first two groups are
reserved for receipt and the report. The final four perform a change
of packet representation and a compiled update. Their data lamps are
all low. Group zero reports exactly when the program permits an alert,
b is high and q is low. All other report lamps are low.

The intervening groups use the four labels 1, 4, 3, 0 of the
[transition table](../../../Rule30/DrumPitchLogicTable.lean) in input order
00, 01, 10, 11. Each group returns the entire packet to its starting
label. These five-block command sequences implement all three choices.

| Query | Operation indices | Raw data lamp |
|---|---|---|
| None | 2, 2, 2, 3, 12 | 0 |
| Phase zero | 16, 10, 12, 17, 8 | b AND NOT q |
| Phase one | 4, 9, 10, 2, 3 | b AND q |

For Pitch, n = D−6. A child of rank i with position z requests
group (5i+column)R+z, where column is 4 for phase zero and 2 for
phase one. The two phases cannot request the same group because the
indices differ modulo five. All requests lie in [2, 15R), within the
available groups. Thus a raw high identifies exactly a child of the
current phase. The closing update sends (b,q) to (0,q XOR (b AND toggle)).
Both choices of phase use the same initial command stock.

## Verification

- [Selector](../../../Rule30/DrumPitchLogicSelector.lean) and
  [Stream](../../../Rule30/DrumPitchLogicStream.lean) check the command sequence
  and both columns, for arbitrary queries and all four input pairs.
- [Panel](../../../Rule30/DrumPitchLogicPanel.lean) proves that the input pin
  is low before every receipt. [Period](../../../Rule30/DrumPitchLogicPeriod.lean)
  establishes the blank east and ultimately periodic west.
- [Line](../../../Rule30/DrumPitchLogicLine.lean) defines the assisted recurrence.
  [Routing](../../../Rule30/DrumPitchLogicRouting.lean) and
  [Bridge](../../../Rule30/DrumPitchLogicBridge.lean) compare its outputs with
  Pitch. [Universal](../../../Rule30/DrumPitchLogicUniversal.lean) states the
  halting and recurrence results for this assisted observation.
- [Python](drum_pitch_logic_selector.py) separates unedited finite
  tests from an assisted replay. In the latter, group 2 of slot zero
  supplies a high to slot 3 with N = 1. The rear phase has already
  changed by then, so the returning high produces the next high at
  local group 3. With initial bit zero every sample stays low in this
  experiment. The full transfer alphabet check is symbolic.

```sh
lake build Rule30.DrumPitchLogicUniversal
make orbit_fast
python3 -m unittest discover -s tests -p test_drum_pitch_logic_selector.py -v
```
