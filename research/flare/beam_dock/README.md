# A moving command can break a stationary heartbeat

The [Flare receiver](../../../Rule30/FlareBeamReceipt.lean) accepts a genuine moving head bit at any chosen command of the eight-rule Latch source. The bit can be written during the run. A high breaks the heartbeat at site 2, and a low leaves it intact forever. Flipping that one cell at contact reverses the verdict.

**Each command needs a separate initial row.** The time, location and preparation are computed externally for a chosen command. No detector has yet selected an unknown halt command from an unbounded computation on a single orbit.

## Hardware and schedule

The [mount](../../../Rule30/FlareBeamDock.lean) receives a bit at tick `T`, site `A`, followed by five zeros. At installation it preserves every source site at or east of `A − T`. On the west side it solves the Rule 30 update backwards for a plain Flare boundary at tick `T`. The required data are the strict past of the rays starting at `A − T` and `A − T + 1`. Computing those traces can require simulating the source nearly up to contact. The preparation is specific to the input, and the chosen appointment may itself reveal the bit.

For a high, [the first vertical 00 at site 2](../../../Rule30/FlareBeamPlate.lean) ends at tick `T + 2A − 1`. For a low, a permanent shield forms. The west medium is already running before contact and follows the same clock through the appointment.

For the literal TrackUniform row, [the alignment proof](../../../Rule30/FlareBeamAim.lean) chooses one of 143 authentic visits at a chosen rank. For a moving site `X` it sets `A = 36700160 × (1 + X)` and translates the source by `A − X`. Exactly one visit satisfies `38 + A + 39T ≡ 124 (mod 143)`. Its arrival date equals the existing 35-block target exactly. The raw source visits at every rank through the appointment, including all their retries, remain on the translated orbit.

The [bank theorem](../../../Rule30/FlareBeamBank.lean) combines the output dates of separate rows mathematically. The three-pulse test on this union detects two-counter halting. The union requires an external observer. The current construction has no physical merger or rearming mechanism. From command 85 onward the incoming beam even satisfies the 386-zero hypothesis of the [complete phase classification](../../../Rule30/FlareBeamCases.lean).

## Replay with a smaller source

```sh
python -m research flare_beam_dock 0
python -m research flare_beam_dock 1
python -m unittest discover -s tests -p test_flare_beam_dock.py
```

The replay uses the smaller Quiet source with eight appendants, a one-bit program payload and a short return distance. It checks all previous heads, the contact window, every tick of column 2 through the predicted arrival, then repeats with only the contact cell flipped. The enormous TrackUniform grid dates are handled by Lean.

| Raw input | Head trace through command 10 | Contact tick | Site | First 00 ends | With flip |
| --- | --- | ---: | ---: | ---: | ---: |
| X0 | `10000000001` | 6,139 | 196,529 | 399,196 | None through 399,196 |
| X1 | `01000000000` | 8,185 | 262,023 | None through 532,230 | 532,230 |

The X0 high was appended at runtime. Command numbers start at zero. The physical tick scales on the two rows differ.
