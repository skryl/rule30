# Hub, three admissions at a fixed Rule 30 head

Every 69,537 ordinary Rule 30 ticks, three live bits appear at the same
three sites. One departs, the other two move up and one new bit arrives.
The arriving bit can depend on the departing bit and both remaining
bits. The three most recent arrivals are present **simultaneously**.
This is a three-slot shift register with feedback. Its capacity is fixed.

| Quantity | Physical location and time on turn `k` |
| --- | --- |
| Logical head `H` | Invert site 4 at tick `69537*k` |
| Waiting bits `W,C` | Sites 6 and 7 at that same tick |
| Command | Sites 3359 through 3377 at offset 62,218, low bit first |
| Admission `A` | Site 3372 at offset 62,231 |
| Next triple | Same three sites at offset 69,537 |
| Heartbeat | Site −850 at offset 1,291, high unless the triple is 000 |

## One recurrent physical write

Each turn selects two control bits, `carry` and `mask`. Their effect is

```text
A = mask XOR (carry AND H AND !W AND !C)
(H,W,C) ← (W,C,A)
```

With carry disabled the masks can be any stream written into the initial
western data. For a known carry sequence every mask is recoverable from
four consecutive head samples. With carry enabled a departing one can
cause another one to be written on the same trajectory. The only rule
applied after initialization is Rule 30. The controls are preset.

Inside each turn, a Holly flight lands near site 4752 at offset 59,241.
After 229 routing commands the arriving packet has one of five shapes.
The next command is 503059 minus the mask. Thirteen ticks later a
ten- or twelve-cell packet has the new admission as its first bit.
The two possibilities for that bit agree on the remainder of this
packet. Ten commands of value 327684 then translate the packet back to
a Holly state. A final 552 commands restore the fixed head.

The proof includes a causal check. In a **separate diagnostic trajectory**
replace site 3372 at any admission by either Boolean. Over the next three
turns the fixed head reads the former waiting bits in order and then the
chosen bit. Every subsequent controller operation still works. No
diagnostic edit is used to run a program.

## A cyclic tag example with an exact alarm

Use the repeating appendants `001, ε, 001`. The control string is
`c0c`, where `c` enables carry and `0` forces a zero. The tapes
`ε, 1, 01, 001` stay within capacity under any sequence of these two
appendants. Pad a tape with zeros on the right to make the three logical
bits. When the current tape is `1` and the appendant is `001`, the new
one is the actual admission at site 3372.

| Initial tape | Successive triples | Sensor |
| --- | --- | --- |
| `1` | 100 → 001 → 010 → 100 → … | Repeats every 208,611 ticks forever |
| `01` | 010 → 100 → 000 → 000 → … | First missing high at tick 140,365 |

Both runs share one pair of periodic exteriors. Their traces at −850
differ **only** on missing highs, once per empty turn. The first run
generates a new one every third turn. Removing any one of these
regenerated bits makes all subsequent turns empty, even arbitrarily
late in the run.

An observer can detect emptiness with either of two fixed local tests.
At any ordinary tick, a match occurs exactly when the tick is
`69537*k+965` and turn `k` starts with an empty tape.

* The horizontal test compares 18,447 cells starting at site −18929.
* The vertical test compares 18,080 successive samples at site −850,
  starting at the indicated tick. Confirmation takes 18,079 more ticks.

These tests require no supplied phase and have no startup matches before
the first eligible tick. They detect the physical 000 triple. For the
tag fragment above that is precisely the empty tape. With arbitrary
mask instructions, 000 can be an intermediate state.

## Replay

Build the native runners in the repository root. The first two runs use
the same control sequence. The third flips only the fourth admission.

```sh
make orbit_fast preload_fast
python3 -m research hidden_tile_holly_hub 100 --scan
python3 -m research hidden_tile_holly_hub 010 --scan
python3 -m research hidden_tile_holly_hub 100 --scan --flip 3
python3 -m research hidden_tile_holly_hub 101 --program 0001011100
HUB_FULL=1 python3 -m unittest discover -s tests -p test_hidden_tile_holly_hub.py
```

Each CLI run uses one light cone through the last displayed return.
The program alphabet is `0`, `1`, `c` and `x` for constant zero, constant
one, conditional carry and inverted conditional carry. The optional
`--scan` tests every complete vertical window. The replay samples the
horizontal pattern at each expected phase. The Lean proof covers all
ticks for both detectors. For the diagnostic, the pin sample precedes
the inversion.

## Proof map

The Lean entry point is
[HiddenTileHollyHubExample.lean](../../../Rule30/HiddenTileHollyHubExample.lean).
The files use namespace `Rule30.HiddenTile.Holly.Home.Hub`.

| Module suffix | Main statements |
| --- | --- |
| Keys, Gate, Turn | Explicit command lists, packet certificates, `Round.pin`, `Round.returns`, `Round.write` |
| Run, Queue | One trajectory, `Ready.three`, `Ready.retained`, `independent`, `recovered` |
| Period | `periodic` provides periodic exteriors common to all initial triples for each ultimately periodic controller |
| Alarm, Clock | `Ready.vertical`, `Ready.spatial`, `Ready.compare`, `Ready.forever` |
| Tag | `always`, `Loaded.pin`, `Loaded.vertical`, `Loaded.spatial`, `Loaded.forever` |
| Example | `silent`, `stop`, `firstMiss`, `regenerates`, `lost` |

The finite replay builds the western prefix required for the selected
number of turns. For infinite periodic controls the mathematical
installation uses an eventually periodic west and a blank east. The
western period may depend on the controller. Nothing here supplies an
unbounded queue, arbitrary cyclic tag appendants or a proof of
universality.
