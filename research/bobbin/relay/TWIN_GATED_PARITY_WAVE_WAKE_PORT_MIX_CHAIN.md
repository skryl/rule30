# A mixed result with a repeatable physical reset

At each positive loaded width, choose **any one lower bit** and the
independent arithmetic bit. An autonomous launch gives the four
literal outputs `0001` at a common date and lane. Three immediately
preceding lanes reset to `110`. The output can enter any finite
sequence of Boolean accumulator instructions, three ticks per
instruction, with the same three-lane reset at every boundary.

A second experiment starts at precisely that AND. It uses fresh
individual cells from the initial row. One new cell joins the
dependence of the result in every tick, for any prescribed finite
number of ticks. This is an alternative to the later instructions.

[Main theorem](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainProgram.lean) ·
[Initial patch](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainPatch.lean) ·
[Encoder](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainFeed.lean) ·
[Replay](bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain.py) ·
[Tests](../../../tests/python/bobbin/test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain.py)

## A two-input gate

Use the [loaded arithmetic register](TWIN_GATED_PARITY_WAVE_WAKE_PORT.md).
Lanes are relative to a reference point moving one site west each
tick. Let D be its last loaded tap, P its half-period and T the
loading date. Two operands already exist on its unmodified orbit.

* D carries the live debit with a polarity determined by the word
  and the time.
* D−4 carries a function of the lower register alone.

For the second statement the relevant guarantee is odd parity of
the D−4 truth table over every lower word at a common phase. At
width one this means nonconstant. At higher widths its algebraic
degree equals the width. To see why, D−1 stays low. Rule 30 forces
D−3 = D−2 and consequently D−4 is the XOR of successive D−2
values. Over one half-period the XOR of the D−2 controls is one,
since D complements. Divide these controls into four residues.
The XOR of the first two residue parities or the last two is one.
These are exactly two candidate phases of the D−4 truth table.
[Harvest](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainHarvest.lean)
and [Choice](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainChoice.lean)
select a pair of lower words differing at a prescribed bit.

After a sufficient delay, start on one of those two phases at
tick S. Preserve both operand samples and everything from D
eastwards. Arrange D−3 through D−1 to read `110`. This makes
the first two incoming pairs at D−2,D−1 equal to `10` and
`(!R)0`, where R is the original D−4 sample. Next supply
`11,01,00`. Because D+1 was high, these five ticks leave

```text
lane         D   D+1  D+2  D+3
at S+5       1    1    0   D(S) AND NOT R
```

The two other old downstream cells may be arbitrary. One fixed
polarity of the debit suffices to produce literal AND for the
chosen word pair. The lower word with R high suppresses either
arithmetic value. The polarity is chosen for the other word.

## Using the result

[Block](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainBlock.lean)
checks the strip with the kernel. [Code](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainCode.lean)
iterates it on one orbit. In each pair the first digit is D−2.

| Map on the last bit | Three successive pairs |
|---|---|
| Keep | 00 11 01 |
| Complement | 00 00 00 |
| Clear | 10 10 00 |
| Set | 10 01 00 |

For example, keep on a high input and clear on a low input to
form a conjunction of arbitrary finite length. The output on
D+3 is a literal bit at every third tick.

The encoder computes two more initial cells per tick by inverting
the eastgoing edge of the light cone. It can use the lower word,
the requested commands and a single reference debit. The exact
same changes work for both arithmetic alternatives. The lower
word and command encodings can overlap. The phases of the periodic
tails stay fixed and the nonnegative lanes are untouched through
loading. The replay uses independent prefix XORs of the two
eastward columns and a net correction at D−4. All changes are
made on the initial row.

## Direct dependence on fresh physical bits

Let H be the site at tick zero whose eastgoing characteristic
meets the new AND. Independently toggle sites H−1, H−3, H−5,
and so on. The intervening sites H−2, H−4, … may be set to
any fixed pattern of toggles.

For characteristic H−2j define Q(j,t) as the XOR of its values
over the four original cases and all choices of the first j
fresh bits. This measures the highest-degree coefficient of
the physical truth table. It is an identity across launches.
The machine need never compute these XORs.

At the next operation the fresh bit flips the center and leaves
the right input unchanged. The XOR difference of the two OR
values equals the complement of that right input. This gives

```text
Q(j+1,t+1) = Q(j+1,t) XOR Q(j,t).
```

The [AND is first](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainArrival.lean)
on its own characteristic. All other columns start with zero
coefficient. Induction places the first one in column j exactly
at S+5+j. At that tick the right input is the previous result,
the old target has zero full coefficient and the updated target
has coefficient one for the enlarged table. Thus the degree
increases in **every** tick at the same west-moving lane.
[All eight input triples](../../../Rule30/BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainPins.lean)
are attainable at every depth by also varying that target's pad.

This full degree does not identify the entire Boolean function.
The raw toggles can alter later reset commands. Both experiments
consume finite prepared data, and neither supplies autonomous
unbounded storage access or a universal halt test.

## Replay

The compact run used tap addresses 30 and 118. It checked all
four AND cases, nine following instructions and 128 fresh-bit
launches through degree five. The deep AVX-512 run used a third
tap at 214124. Words 3 and 1 differ at lower bit 1. Loading
occurred at tick 18447, the operands met at 143975 and D+3
produced `0001` five ticks later. The nine instruction tables
matched the compact replay, and 48 separate launches checked
the fresh-bit claims through degree four.

```sh
lake build Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainProgram
make preload_fast orbit_fast
python3 -m unittest tests.python.bobbin.test_bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_parity_wave_wake_port_mix_chain --deep --depth 2
```
