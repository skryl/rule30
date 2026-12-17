# Delayed 0110 writes on a period-13 receiver

A fixed Rule 30 patch recipe gives the growing [Clave](../field_carry_clave/README.md)
source a sequence of physical write tests. Every occurrence of phase
five up to and including the first mark has a local Binary Queue job.
On a negative source these jobs continue forever.

* A zero job has the literal table 0110 and a singleton zero.
  Six ticks later its complete new tape is empty.
* The first high job has the same table and a singleton one.
  It writes **0110** onto four actual Queue data cells after 170 ticks.
  Twelve ticks later both ones reach the front.
* The first loss of the site-0 oscillator follows that write. From
  the same history, replacing the four outputs by **any of the
  fifteen other words** prevents every loss forever. Flipping either
  returned high at the later launch has the same effect.

The receiver monitors site 0 against thirteen ticks earlier on
every tick from 13. The first disagreement coincides with the
first 0010 at sites −3 through 0. There is no command count,
address, launch schedule or upper bound in either detector.

## Source and jobs

The source is Clave's eight-phase tag program, with
[Siren](../../compass/siren/README.md) applied unchanged. For a word of length n,
the original source spends n+1 turns writing commands. Those
commands start with one negative turn, then test the n letters,
then continue generating negative turns forever. The source queue
keeps growing. Every positive tests a generated head.

Number turns j from zero **including the entire writer pass**.
The original phase-five pop number is i = 8j+5. Its corresponding
Siren instruction has index 4i. Use one local job at

```
T = 182 + 26i = 312 + 208j.
```

Before the first mark, the physical selector equals the current
compiled head. The local job's **whole successor tape** equals
what that Siren instruction appends to its actual surviving tape.
[Issued](../../../Rule30/CompassBellCrestTempoFieldCarryCarolIssued.lean)
proves this at the level of the live parser. No launch result is
assumed. On a high the original Siren machine goes on to reproduce
the flag in trains of unbounded length.

The physical jobs are separate one-command computations. The
surviving Siren queue is carried in the source proof. It is not
passed as a physical input from one job to the next. The positive
condition for this family is the presence of a literal one. The
arbitrary-stream version accepts a supplied stream of bits. No
unrestricted Marked Queue sender has been constructed.

## Physical stations

Use the [Beacon](../../forward_loom/beacon/README.md) cuts and the
[Chime](../../watch_head_canal/chime/README.md) writer. Set

```
m = 2j+3
a(m) = 1+3m+9m(m−1)/2
d = a(m)+2+8m
b = 533d
```

The epoch T is 104m. At that tick sample b+33. A low selects the
local calibration with header beginning at b+61. A high selects
the one beginning at b+39. Both use period 2 and the same raw
program 0110, empty, empty, empty.

| Input | Head site | Header sites | First output | Time |
| --- | ---: | --- | --- | ---: |
| 0 | b+57 | b+61 through b+64 | empty | T+6 |
| 1 | b+33 | b+39 through b+42 | 0110 | T+170 |

The low calibration uses 0x6ec367964b51329c. Its full initial
comparison band and full empty parse agree with the untouched
period-533 medium. Thus ordinary misses keep the medium unchanged.
They do not send distinct physical packets to site 0. The active
calibration uses 0x1af8786329c. The four flag cells are at
b+201, b+200, b+198 and b+195. The returned ones at T+182 are
at b+212 and b+210.

The first successful port trial follows 88+8m+129d harmless trials.
The stationary oscillator first fails at

```
T + 1169 + 1677d.
```

The proof admits arbitrary eastern data beyond the active slot.
That same freedom holds in all sixteen controls. Each control
restarts ordinary Rule 30 after the single diagnostic assignment.
There are no edits in the original installation.

## Encoding and scope

For every slot i the interval from 533a(i)+1 through 533a(i+1)
is determined independently. The only active slots are those
with i = 2j+3 and a high input. For a finite literal word, letter
k counting from zero occupies turn n+2+k. Each active interval
uses the fixed Chime profile at epoch 104i, recovered by reversing
Rule 30 against a blank eastern boundary. All other intervals are
unaltered periods. Both exteriors repeat the same Canal medium.

There is no first-hit search, chosen last receiver trial or simulated
command history. Finite words do bound the number of distinct
literal controls. The indefinitely many later negative jobs all
use the periodic background. The separate stream theorem permits
unbounded active positions and has no final slot. Each finite
prefix determines an initial interval of the physical row.

## Tests

For input 1 the first three jobs are empty writes. The high starts
at 936, writes at 1106 and exposes its pair at 1118. The first
stationary 0010 occurs at 716507. For 001 seven complete misses
are followed by the write at 1938, the pair at 1950 and the first
0010 at 2374215. Both first dates were checked by ordinary
light-cone evolution from the assembled initial row.

```sh
lake build Rule30.CompassBellCrestTempoFieldCarryCarolResult
python3 -m unittest discover -s tests -p 'test_compass_bell_crest_tempo_field_carry_carol.py'
python3 -m research compass_bell_crest_tempo_field_carry_carol 1 --full
python3 -m research compass_bell_crest_tempo_field_carry_carol 001 --full --controls
```

The Python replay executes the compiled tag program separately.
It reconstructs each launch from the exact initial light cone and
compares the raw bands, generated data cells and return. The optional
control checks reuse Chime's local all-sixteen certificate on the
verified launch neighborhood. The full mode additionally scans the
stationary face from tick zero through the predicted first report.
Default mode scans only through tick 5000.

[Stream](../../../Rule30/CompassBellCrestTempoFieldCarryCarolStream.lean)
and [Alarm](../../../Rule30/CompassBellCrestTempoFieldCarryCarolAlarm.lean)
prove the arbitrary-stream result.
[Blank](../../../Rule30/CompassBellCrestTempoFieldCarryCarolBlank.lean),
[Slots](../../../Rule30/CompassBellCrestTempoFieldCarryCarolSlots.lean) and
[Move](../../../Rule30/CompassBellCrestTempoFieldCarryCarolMove.lean)
prove the full raw transitions.
[Veto](../../../Rule30/CompassBellCrestTempoFieldCarryCarolVeto.lean)
and [Controls](../../../Rule30/CompassBellCrestTempoFieldCarryCarolControls.lean)
prove the diagnostic effects.
[Result](../../../Rule30/CompassBellCrestTempoFieldCarryCarolResult.lean)
gives the finite code, first dates and correspondence with the
Siren source.
