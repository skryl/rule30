# Branch-independent addresses on the two-counter orbit

`Rule30.Two.Six.Valve.Grid` gives every instruction two disjoint
time windows and one physical alarm ray. The windows and ray
number are functions of the initial dimensions and instruction
index alone. At the end of either stage the same raw cell tells
whether the destination instruction is HALT.

The writer still uses an external feedback controller. Its
arrival time inside each window depends on physical responses.
The program table, command, echo sample, and digit gates work as
in [Cursor](../valve_cursor/README.md). This result isolates what
can be scheduled before running the program.

## Fixed control block

Write `m+1` for the number of labels, `q` for the destination
number and `h` for the bit saying that the destination is HALT.
Each numeral below is a three-bit letter in the moving log.

```
6, h, (m−q) copies of 0, (q+1) copies of 6
```

The first part is a valid auxiliary record with label 0 and
one or more digits. The final run of 6 starts the next arithmetic
record. The writer then appends the next base-six word, preserving
all earlier records. The control block always uses `m+3` letters.
The alarm bit is the first bit of its second letter.

Let `H` be the raw program header length, `W₀ = X₀+Y₀+1` the
initial digit count, and `N₀ = pc₀+1+W₀` the initial record length.
Number transitions from zero. Before transition `n` the number of
letters, frontier, and alarm ray number are

```
Nₙ = N₀ + n(m+4+W₀) + n(n−1)/2
Fₙ = H + 3Nₙ
Aₙ = Fₙ + 3
```

These positions hold even with arbitrary physical interventions
at earlier low-digit contacts. Only the unedited trajectory
represents the original two-counter computation in general.
The physical coordinate of ray `Aₙ` at tick `t` equals `t` plus
its installation-specific tap position, measured in the original
coordinates where the right edge starts at 14. Different
installations can have different tap positions for the same ray
number.

## Time windows

For the unedited trajectory define the half-open interval

```
I(f) = [9 ⋅ 2^(f−6), 9 ⋅ 2^f)
```

The first alarm sample comes in `I(Fₙ + 3(m+3))`, at the end of
the control block. The second comes in `I(Fₙ₊₁)`, after all new
digits and the sentinel are in place. These intervals occur in
strict chronological order, including across successive steps.
The first block adds at least nine raw positions and the
arithmetic word adds at least six. That last bound matters for
the smallest two-counter input, where adjacent windows touch
at the excluded upper endpoint.

At frontier `i` one letter advances the clock by `k⋅2^i`
for `1 ≤ k ≤ 63`. The frontier then increases by three.
Telescoping gives

```
(2^b − 2^a) / 7 ≤ elapsed ≤ 9(2^b − 2^a)
```

for a block advancing from `a` to `b`. Boot takes less than
`8⋅2^F₀` ticks. These estimates give both window endpoints.
The first bit of the old sentinel changes from 1 to 0 in every
transition. Thus the elapsed time of transition `n` is divisible
by `2^Fₙ` and never by `2^(Fₙ+1)`.

## Lean statements

Build with `lake build Rule30.TwoSixValveGridHeader`. All names
below are in the `Grid` namespace.

- `closed`, `geometry`, `edits`, `signal` and `early` cover
  address growth and both post-contact futures.
- `installed`, `report`, `early_report` and `equivalent` identify
  genuine Rule 30 samples from one installation. Both readings for
  transition `n` give precisely the stopped predicate after `n+1`
  ordinary machine steps. An initially halted configuration stays
  halted.
- `minimum`, `cost`, `inside`, `unique_window`, `slot` and `order`
  give the valuation and nonoverlapping bounds.
- `late_report` repeats a checkpoint sample every `2^(Aₙ+1)`
  ticks along the same moving ray. `opposite` proves inversion
  after `2^Aₙ` ticks, from any starting time.

Consequently a window identifies the possible stage at a given
tick, but does not certify that the tick is its arrival. Reading
the whole window indiscriminately produces false positives. The
guard letter is written using the known destination's table entry.
A stationary, all-tick detector and autonomous physical write
timing remain open.

## Replay

```sh
python3 -m research two_six_valve_grid
python3 -m research two_six_valve_grid --halt
python3 -m research two_six_valve_grid --finish --max-rays 28
python3 -m research two_six_valve_grid --halt --finish --max-rays 28
python3 -m unittest tests.python.two_six.test_two_six_valve_grid
```

The two single-label examples both start with both counters
zero. Their common alarm ray is 13. The control window is
`[73728,4718592)` and the full checkpoint window is
`[4718592,301989888)`.

| Program | Tap distance from edge | Control tick | Full tick | Raw bit at both |
| --- | ---: | ---: | ---: | ---: |
| Increment X and loop | 36 | 2,468,233 | 137,210,249 | 0 |
| HALT | 31 | 1,741,355 | 46,830,123 | 1 |

The replay enumerates exponentially long column periods. The
default command stops after the control block. The full
checkpoint costs more memory and time. `--edit` with `--finish`
toggles the first digit at the physical contact, outside the
unedited time theorem.
