# A physical enable for the Pulse110 oscillator

[Open the interactive run at tick 22](https://rule30.computer/#circuits?demo=growth&mode=bell110&t=22)

Two successive laps deliver **the same eight-cell packet** to a
receiver running the same command. A ninth cell, produced earlier on
that orbit, decides whether the heartbeat misses a high. A diagnostic
flip of just that cell reverses the result and leaves every later
command usable.

```sh
python -m research forward_loom_braid_bell110 4
python -m research forward_loom_braid_bell110 4 --flip 0
python -m research forward_loom_braid_bell110 4 --flip 1
python -m unittest discover -s tests -p 'test_forward_loom_braid_bell110.py'
```

## One orbit

| Lap start | Incoming ABC | Packet after 17 ticks | Enable cell | Result after 39 ticks |
| ---: | --- | --- | --- | --- |
| 0 | 111 | 000 | 1 | 001 |
| 39 | 001 | 000 | 0 | 010 |
| 78 | 010 | 111 | Either | 000 |
| 117 | 000 | 001 | Either | 111 |

The four laps repeat indefinitely. The first two packets are blank
on all eight sites. Their ninth cells are at tick 17, site −1 and
tick 56, site −19. The other two packets give the listed result for
either setting of the ninth cell.

At lap k the origin J is −18k and the time T is 39k. The sender takes
17 ticks and moves nine cells west. The enable lies at (T+17,J−1).
The receiver takes 22 ticks and moves another nine cells west. Its
outputs agree with the Pulse110 enabled instruction for a high enable
and the ordinary instruction for a low enable on all four phases.
The two middle data samples at (T+17,J−4) and (T+39,J−13) are both
low precisely when the lap starts at 111.

## Detect the missing high

At every ordinary tick t choose site `1−floor(6*t/13)`. Stay in that
column from t through t+5. Six consecutive zeros identify precisely
the active enable events. With the 111 start, these tests succeed at
ticks 17, 173, 329 and every 156 ticks thereafter. The starting site
moves between tests. Unrelated sites are outside this claim.

The ordinary run never edits a cell. The replay measures every test
directly from the evolving Rule 30 row. The flip option is a causal
diagnostic and is outside the ordinary detector guarantee.

## Install the board

Install the eight little-endian bits of `128*A+32*B+16*C` at sites
0 through 7. Choose any of the four incoming triples in the table.
Start y at zero and repeat the following two lines once per lap.

```python
y = _evolve((y << 26) | 58916353, 17)
y = _evolve((y << 31) | 1048514347, 22)
```

For n laps, install `preload(word(y, 57*n), 39*n, (0,), "auto")` on
−57n through −1. The same control tape works for all four inputs.

## Scope and proofs

Lean namespace `Rule30.ForwardLoom.Braid.Bell110` covers the following
results in `Rule30/ForwardLoomBraidBell110*.lean`.

- `Guard` and `Table` check both command cones and all continuations.
- `Turn` proves the physical enable and substitutions. `Series`
  establishes indefinite recurrence and a common periodic western
  tail for all inputs.
- `Contact` proves `twoInputs`, `effect`, `afterChange` and `breakIff`.
  The equal packets recur with opposite physical enables, and both
  edited branches can continue indefinitely.
- `Local` and `Alarm` prove the exact moving detector at every
  ordinary tick, including all intermediate offsets. `Pin` proves
  that on a blank packet the first five samples at receiver offset
  3 stay low. The last is the complement of the ninth cell even
  under a single diagnostic replacement of that cell.

The enable is generated on the orbit and the only command pair
repeats forever. This four-state source makes a periodic event.
An unbounded machine would still need a way to produce the event
exactly on halting computations. The oscillator moves west.
Universality and a universal halt signal remain open.
