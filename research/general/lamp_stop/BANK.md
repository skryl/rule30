# Two controller turns with a physical broadcast bit

The [Bank theorem](../../../Rule30/LampStopBankSource.lean) tests whether
a supplied Track controller word starts at halt, reaches halt on the
next step, or reaches halt one step later. The input may have any
positive number n of real controller symbols. The hypotheses ask for
a ready word, a ready successor when the first turn is live, and
nonempty outputs on live symbols. The full binary Track substitution
payload is unnecessary for this detector.

The fixed detector watches one 193-cell word at sites −194 through −2.
If it occurs, it occurs exactly once, at Bank.date(2n). No clock,
scan of an output tape or external decision is needed. This bounded
lookahead does not decide eventual halting.

## How two passes suffice

The [Wheel](../grid_revisit/WHEEL.md) retains two bits. Each local
action occupies exactly 21,176 ticks and moves the edge 7,480
sites west. The next action starts from that edge. Bits are called
low and high according to their logical roles.

1. **Request strip.** Only a flagged broadcast symbol toggles low.
   High stays zero. A valid broadcast word has at most one flag,
   so the generated low value g is the broadcast choice.
2. **Response strip.** In broadcast mode low keeps g. In prefix
   mode it accumulates the current parity as symbols pass. For
   each symbol, low selects one of two local output parities to
   XOR into high. Each symbol therefore contributes at most three
   meaningful table bits across the two strips. The installer
   never computes g or the running parity.
3. **End table.** One more Wheel action uses the initial leading
   symbol and the pair just produced. In broadcast mode the first
   output symbol uses the corresponding carry. In prefix mode
   the leading symbol starts at parity zero. The table tests
   the three possible halt positions and drives the detector.

[Bank.flags](../../../Rule30/LampStopBankFlags.lean) proves equality
with both full framed Duo carries, including the effects of leading
cells. The compact representation omits shadows, guards, padding and
the last marker. These contribute no flags. Before every action the
two accumulated bits are readable at neighboring physical cells on
a fixed schedule.

## A one-cell causal check

At tick 21176n + 117 read the raw bit at Bank.pin(n). For a
broadcast this is g. Leave the physical run alone. In a **second**
run toggle only this one generated value. No other site at this
tick is changed. [Bank.openCause](../../../Rule30/LampStopBankBroadcast.lean)
proves that the final raw pair will now be the complementary choice
and its actual output parity. The same installed end table acts
on these altered values. Its stationary verdict is proved at
every tick, including before the diagnostic edit. Different
branches can have the same decision.

[The concrete example](../../../Rule30/LampStopBankCases.lean)
uses the universal interpreter's label 61, with X = 1 and a check
of Y. At tick 84,704 the entire western continuation is identical
for the two values of Y. Changing g alone switches **both** final
bits and reverses the alarm.

| Y | Tick 84,821 at site 2,204,783 | Pair at tick 169,443 | Pair after changing g | Actual alarm | Alarm after changing g |
| --- | --- | --- | --- | --- | --- |
| 0 | 1 | 11 | 00 | 14,920,548 | Never |
| 1 | 0 | 00 | 11 | Never | 14,920,548 |

```sh
make orbit_fast hidden_tile_pin
python -m research.general.lamp_stop.bank 0
python -m research.general.lamp_stop.bank 1
python -m unittest discover -s tests/python/general -p test_lamp_stop_bank.py
```

The default AVX replay ends at tick 196,690 on the detector's
one-cell input. It omits the large downstream detector. Pass
`--alarm` for the costly installation and checks around the predicted
report date. The all-time claim comes from Lean.

## Where the causal link ends

[Bank.openDetector](../../../Rule30/LampStopBankEast.lean) proves that
only 122 initial cells east of the launch edge are needed. Everything
farther east is arbitrary. A second experiment on that side can
display full output tapes on the same orbit. Its activity cannot be
the source of this verdict. Such a combined setup duplicates input
information. The direct causal connection above concerns the two
controller strips themselves.

For actual substitution slots controlling a smaller stationary
train, see [the masked detector](MASK.md). For unrestricted computation
the repeated supply of new data and commands from the same evolving
tape remains open.
