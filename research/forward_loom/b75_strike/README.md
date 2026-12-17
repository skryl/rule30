# A stationary all-tick alarm for an accepted timing gap

A [Track Clock](../../track/clock/README.md) command arrives as one raised bit.
The first [meter](../b75_meter/README.md) required observation
on the next tick. This circuit gives each accepted gap its own
**4,580-cell spatial word**, readable on every tick at one fixed location.
[Lean excludes false matches](../../../Rule30/ForwardLoomB75StrikeAlarm.lean),
including before startup, between returns and across arbitrarily many
commands.

The input remains an intervention. If the Walker dates are `D(k)`,
raise the normally low cell at **site −8** for the update from tick
`D(k)+19`. Use ordinary Rule 30 on every other tick. The program is
the same for every pulse sequence. Its western exterior is periodic
and its eastern exterior blank.

| Point in the experiment | Observation |
| --- | --- |
| Tick D(k)+19 | The one-cell input is normally low. |
| Tick D(k)+978 | The word at sites −4,976 through −397 appears exactly for an accepted gap ending at this command. |
| Tick D(k)+1,464 | An accepted gap causes one missing high at site −881 on the launch signal. |

The spatial word is the [Holly Nine detector](../../hidden_tile/holly_nine_countdown/README.md)
translated twelve cells west. Its full pattern is important. A low on its
own is common at the sensor.

## The exact statement

For the eight-rule Walker dates, the word occurs at tick `t` if and
only if there is a gap `k` with both properties below.

- `t = D(k+1) + 978`.
- `D(k+1) − D(k)` in ordinary ticks is 0, 1, 2 or 4 modulo seven.

The initial Walker date never qualifies. More generally, for any
strictly increasing sequence of dates divisible by 524,288, the same
test applies to the initial wait and every subsequent gap.

Three indicated gaps, at indices `j`, `j+10`, `j+20`, somewhere in
the stream are equivalent to halting for the fixed eight-rule interpreter.
The repeating version admits arbitrarily late starts. **An individual
accepted gap does not mean halt.** The triple check still counts incoming
commands externally. A physical source for the one-bit interventions and
a physical combination of the three results remain open.

## The seven-state gate

A return lasts 524,288 ticks. Since multiplication by two preserves
the accepted residues modulo seven, the circuit can use the number of
returns as its clock. The seven slots use Holly phases 0, 5, 8, 1, 6, 3, 2.

A spin, command 316331 and five more spins prepare the first launch.
The admission pin is exposed six ticks into the middle command.
The following table gives the actual launch phase in each branch.

| Slot | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| No input | 6 | 2 | 5 | 1 | 3 | 7 | 4 |
| Raised pin | 0 | 0 | 0 | 6 | 0 | 6 | 6 |

Only phase zero of this launch reaches the sensor. The two pulse
outcomes merge after the signal has been emitted. On the next return,
a pulse leaves slot 1 and silence advances one slot. The entire
western continuation returns unchanged in both cases.

Each of the 35 launches has extra spins and compensating flight depth.

| Position | Control | Extra commands | Count |
| --- | --- | --- | --- |
| 1 | Seven-command gate, then 34 spins after landing | 36 | 1 |
| 2–30 | Opcode 1 | 36 | 29 |
| 31 | Opcode 4 | 36 | 1 |
| 32–34 | Opcodes 0, 6, 1 | 45 | 3 |
| 35 | Opcode 1 | 40 | 1 |

The timing is `31 × 14915 + 3 × 15572 + 15207 = 524288`.
Distributing the extra commands keeps each flight short enough
for the proof to check every possible detector alignment.
A candidate either has to produce a missing high at a controlled
position or overlaps the next launch's ten known zero ticks.
The detector word cannot straddle that blank.

## Proof and replay

[Chart](../../../Rule30/ForwardLoomB75StrikeChart.lean) and
[Pin](../../../Rule30/ForwardLoomB75StrikePin.lean) verify the exposed site.
[Flight](../../../Rule30/ForwardLoomB75StrikeFlight.lean),
[Sensor](../../../Rule30/ForwardLoomB75StrikeSensor.lean) and
[Region](../../../Rule30/ForwardLoomB75StrikeRegion.lean) handle the signal
and exclusion. [Command](../../../Rule30/ForwardLoomB75StrikeCommand.lean),
[Program](../../../Rule30/ForwardLoomB75StrikeProgram.lean) and
[Supply](../../../Rule30/ForwardLoomB75StrikeSupply.lean) assemble the cycle.
[Wait](../../../Rule30/ForwardLoomB75StrikeWait.lean),
[Stream](../../../Rule30/ForwardLoomB75StrikeStream.lean) and
[Alarm](../../../Rule30/ForwardLoomB75StrikeAlarm.lean) cover the complete
driven trace and the fixed interpreters.

```sh
make orbit_fast preload_fast
python -m research forward_loom_b75_strike 1 --short --scan
python -m research forward_loom_b75_strike 11 --start 3
python -m unittest discover -s tests -p test_forward_loom_b75_strike.py
```

Each input digit chooses a quiet interval or a raised pin. Short mode
runs the beginning of one interval. The optional scan searches the
raw sensor column for the 4,096-tick vertical companion up to the
limit of the preloaded cone. The second example starts in slot 3.
It rejects the first pulse, resets, then produces the spatial word
at tick 525,266 after the next pulse. The replay observes an actual
1,048,576-tick Rule 30 trajectory with two single-cell edits.
