# One initial bit selects a circulating cyclic tag tape or an alarm

[Follow a generated head](https://rule30.computer/#circuits?demo=growth&mode=fourtag&t=208611) ·
[Watch a real halt](https://rule30.computer/#circuits?demo=growth&mode=fourtag&word=00&t=76353) ·
[Change the later contact](https://rule30.computer/#circuits?demo=growth&mode=fourtag&word=10%2FX&t=284964)

The [stationary four-slot circuit](../holly_four_station/README.md)
running N repeatedly implements the cyclic tag program **(110, ε, ε)**
on a bounded family of tapes. Start the orbit at the physical head
contact. The two initial Rule 30 rows below have identical periodic
exteriors and differ at exactly **site 2,571**. Both then evolve by the
ordinary Rule 30 update, with no further edits.

| Site 2,571 | Initial tape | Subsequent tapes | Site −850 |
| --- | --- | --- | --- |
| 0 | 10 | 0110 → 110 → 10 → … | Repeats every 69,537 ticks from tick zero |
| 1 | 00 | 0 → ε | First high missing at tick 76,353 |

**The fixed alarm now means actual tag exhaustion for these inputs.**
A fixed spatial pattern and a fixed vertical pattern detect the same
event. Neither pattern ever occurs on the circulating run. Their start
times on the other run are precisely 76,027 + 69,537r for r ≥ 0. The
two sensor traces differ only on ticks 76,353 + 69,537r, always a
high on the live run and a low on the halted one.

## How the generated data come back

At phase zero, remove the head and append 110 only if the head was 1.
The following two phases remove one bit each without issuing data.
On tape 10 the one surviving old zero comes before all three new bits.
It departs next. The three generated bits then reach the head in order.
The **second generated one** controls the next conditional append.
The same mechanism repeats on every cycle.

The written slots contain a direct padded representation. Complement
each slot and remove the trailing ones. For example, physical slots
1001 give 0110 and 0010 gives 110. The end of a nonempty tape in this
family is always a zero. The padding can therefore be removed without
knowing the history of the run. The all-zero slot state gives the empty
tape. This rule reads out the computation for illustration. The detector
uses only its fixed raw pattern and performs no such decoding.

| Slots | Tape | Phase | Next tape |
| --- | --- | --- | --- |
| 0100 | 10 | 0 | 0110 |
| 1100 | 00 | 0 | 0 |
| 1001 | 0110 | 1 | 110 |
| 0001 | 1110 | 1 | 110 |
| 1000 | 0 | 1 | ε |
| 0010 | 110 | 2 | 10 |
| 1010 | 010 | 2 | 10 |
| 0000 | ε | 2 | ε |

The phase is (5 − tape length) modulo 3. Each step preserves this
relation because the nonempty appendant has length three. The table
covers all eight stationary codes. Only 10 and 00 in this table are
ordinary phase-zero inputs.

## Where the cells are

Use tick zero for the first head contact. On every turn k let T be
69,537k. At T + 1,404, site 1,918 contains the physical complement
of the N admission bit. In the first turn it is 0 for the append
and 1 for no append. The first stationary return is at tick 5,525.
For k ≥ 1 the following fixed observations give tape bits in order
before removing the padding.

| Tape bit | Tick | Site | Observation |
| --- | --- | --- | --- |
| First | T + 31 | 2,560 | Complement |
| Second | T + 37 | 2,547 | Direct |
| Third | T + 11 | 2,556 | Complement |
| Fourth | T | 2,566 | Direct |

A separate diagnostic on the live cycle inverts site 2,571 at
T = 69,537 × 3m. For m ≥ 1 this contact reads a generated one.
The returned tape now follows the 00 branch from that point onward.
The alarm is delayed by exactly T. The physical first-contact
difference at m = 0 is entirely in the two initial conditions.

## Replay and proof

```sh
make orbit_fast preload_fast
python -m research hidden_tile_holly_four_tag 10
python -m research hidden_tile_holly_four_tag 00
python -m unittest discover -s tests -p test_hidden_tile_holly_four_tag.py
```

The replay prepares the same finite cone for both inputs, then sets
one site. It samples the stationary slots on one raw trajectory and
compares them with an ordinary cyclic tag interpreter. It checks the
entire sensor column and samples each scheduled spatial observation.
The Lean proofs cover every start tick of both patterns indefinitely.

* [Tag](../../../Rule30/HiddenTileHollyFourTag.lean) proves the exact cyclic tag
  step on the eight codes, the local readout and a positive-duration
  simulation with the stationary detector.
* [Start](../../../Rule30/HiddenTileHollyFourTagStart.lean) moves the origin of
  time to the contact cell and verifies the first step, subsequent
  simulation and alarm timing.
* [Period](../../../Rule30/HiddenTileHollyFourTagPeriod.lean) constructs one
  encoding with fixed periodic backgrounds for both inputs and proves
  that exactly one initial site differs.
* [Loop](../../../Rule30/HiddenTileHollyFourTagLoop.lean) proves the tape sequence,
  the rereads, the connection to the following head contact and the
  result of a delayed intervention.

The circuit has at most four occupied tape positions and only three
independent bits at a stationary return. It does not simulate arbitrary
inputs to this program or an unbounded cyclic tag system.
