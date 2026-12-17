# Carrying generated bits through a shift-tag run

A fixed twelve-phase cyclic tag program transmits an arbitrary nonempty
binary message through its queue. Each bit selects between two different
twelve-bit appendants. The third bit of that appendant later reaches the
head. A single Rule 30 orbit supplies both readings. One cell flipped in
transit changes the returned bit and leaves every earlier report intact.

Two inputs differing only by a trailing zero give finite and infinite
runs. Site 8 alone reports the first empty queue. The two extra stations
read payloads, and their locations depend on size. All stations remain
fixed throughout a run.

## Ordinary queue

Write `A = 100000`, `B = 101000`, `C₀ = 000010`, `C₁ = 000001`.
The program starts at phase 0.

| Phase | Appendant |
| --- | --- |
| 0, 1, 7 | A |
| 4 | AA |
| 5 | BA |
| 2, 3, 6, 8, 9, 10, 11 | empty |

Take `r = m+1` bits `v₀ … vₘ`. Set `b = 13(n+1)−2` with
`2r ≤ b` and `c = b−r`. The input consists of the `r` pairs
`Cᵥ A`, followed by `c−r` copies of `AA`. The marked input has
one extra zero at the end.

* Bit `vⱼ` puts a one at command `12j+4+vⱼ`, counting from zero.
  The ordinary rule there writes `AA` or `BA`. Padding pairs
  each generate a single A.
* After `12c` commands the entire generated message waits in a
  queue of `b` six-bit letters, preceded by the extra zero when
  marked. Every old arbitrary input letter has been consumed.
* The third bit of the chosen appendant reaches the head at command
  `12(c+j)+2` on the unmarked input or `12(c+j)+3` on the marked
  input. Both phases have empty appendants.
* On the unmarked branch only every other six-command group replaces
  its letter. The queue first empties after `12(c+b)` commands.
  On the marked branch each group replaces a letter, and the
  leftover zero keeps the shift in place forever.

`Tag.writes`, `Tag.generated`, `Tag.returns`, `Tag.ordinary` and
`Tag.halts` prove these facts with ordinary pop, conditional append
and phase rotation.

## Three physical columns

The clock uses [the nine-sample receiver](../counter_race_pair_tag_shift_column_nine/README.md)
at site 8, initialized on the old field after `92+22r` updates.
Six successive reports start at tick `11g+8` for group `g`. A
five-tick idle interval follows. On the marked branch the clock's
polarity reverses for groups starting at `g = 2c`. On the unmarked
branch the first empty report comes at `T+8`, where `T = 22(c+b)`.
The vertical word `10100101` first ends there. The word `1111` first
ends at `T+11`. Neither word occurs on the marked branch.

Let `L = 22m+3`, `D = 22c`, `X = 44b+256+L`, `Y = X+D`. The only
part of the installed row that depends on message values is the
`L`-site strip ending at X. Every site to its east, including Y,
starts blank. Locality protects the clock through both alarms.
On the infinite branch the high terminal protects it permanently.

For each `j ≤ m`, strip inversion gives X the three samples
`1, vⱼ, [j=m]` at times `22j, 22j+1, 22j+2`. At the intervening
group both gate and seal are zero. The moving right edge transmits
the used samples to Y with delay D. The exact finite hypothesis
`ready` checks this equality only at the gate, value and seal
positions the receiver needs. Before time D the receiving site
is blank.

Each port uses a single latch. At a start pulse the first three
samples of the current nine-sample windows give the gate, value
and seal. A closed latch or low gate contributes no packet. A high
seal closes the latch. The input packet selects `C₀` or `C₁`.
With no input packet, a returned bit x selects `10x000` or the
shifted `010x00` according to the clock. An absent return gives
x = 0. The receiver emits the first bit immediately and stores at
most five more. It has no size, date, queue, or source program.
`bounded`, `all_ticks` and `done` prove the memory bound and
the report at every tick with a full register.

## Why the return exists at arbitrary lengths

In the frame moving right one site per tick, the rightmost L cells
form a triangular map. If a return fixes every site strictly above
a cutoff, doubling its duration fixes one more site. The next bit
is either unchanged or toggled twice. Thus every right-blank row
has a full L-site return at every multiple of `2^L`.
`universal`, `power`, `arrive` and `setup` formalize this argument.
A sufficient scale independent of all message values is given by

```
c = (12m+23) · 4096^ceil(L/12)
n = (c+m+3)/13 − 1
```

Here `4096 ≡ 1 mod 13`. The formula is conservative and grows
exponentially. `Parse.install` is one finite-patch encoder with
fixed exterior periods and zero filler. It parses the ordinary
input word directly. `Parse.every_message` proves all command
reports and exact detection at this scale. `Parse.same_shape`
gives equal patch bounds for fixed n and m.

The small replay uses the weaker sampled equality. In the gaps it
searches ignored positions using only the prefix already installed.
Each candidate must work for **both** choices of the next bit.
For two bits at n = 0 one fixed filler works for all four messages.
The finite search can fail at a particular size. Its success at
small sizes is tested in Python. The unlimited Lean theorem uses
the full return bound and works for every allocation of filler bits.

## Intervening after the write

For `D+16 ≤ 2d` and `d ≤ D`, flip one site `X+d` at tick
`22j+1+d`. At Y the first discrepancy occurs at `D+22j+1`.
The clock and X agree through the necessary windows.
`Cut.changed` and `Parse.every_bit` show that exactly the returned
bit changes through the end of its six-command group. They make
no assertion about later groups after an intervention.

For example, message `10101` at n = 0 uses sites 8, 831 and 963.
Command 29 writes BA. Its third bit returns at command 74 or 75.
Flipping site 905 at tick 119 changes the arrival at tick 177.
The observer's first changed report is tick 186 on the finite
branch and 187 on the infinite branch. The unedited finite run
executes 204 commands and the two alarms end at ticks 382 and 385.

## Scope and checks

The queue calculation and in-flight transport are exact. The
initial strip supplies the information carried by the wave.
The payload value does not alter the clock, the number of generated
letters, or the halt decision. The returned variable item is consumed
at a sterile phase. A productive return feeding a new independent
choice and a size-independent observation region remain open.

```sh
lake build Rule30.CompassGrowthCounterRacePairTagShiftPayloadCode
python3 -m research compass_growth_counter_race_pair_tag_shift_payload 10101 --interrupt 2
python3 -m research compass_growth_counter_race_pair_tag_shift_payload 10101 --interrupt 2 --marked
python3 -m unittest discover -s tests -p 'test_compass_growth_counter_race_pair_tag_shift_payload.py'
```
