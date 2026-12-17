# A growing binary counter on the marked orbit

The three-bit [retained register](../probe_wheel/README.md) has
unbounded higher digits. In the moving frame, ray `j` means physical
site `j+t` at tick `t`. One opening interval is 64,640 ticks.

Start with the subtracting register at zero, an all-zero west tail
and the usual unmarked period-101 eastern stock. Call its row after
`a` opening intervals in the moving frame `age(a)`. Its leftmost one
is at ray `−6−129280a`. Toggle just the site at `14+58176n` to install
the geometric input. This gives a finite patch with periodic tails.

For each `i ≤ n` the next opening row has age `a+i` and distance
`n−i`. The entire region below ray 11 agrees with the corresponding
unmarked row. The geometric zero bit at ray 0, eleven ticks after
the opening, is exactly `[i=n]`. At tick 16 the two low physical
bits hold on zero and otherwise decrement. At tick 17 their zero
test feeds the retained third bit. The complemented bank value
is the increasing binary residue.

## Read at any precision

Let `P(k)=8·2^k`. Compare the unmarked rows at ages zero and `P(k)`.
The highest differing ray is `tap(k)`. The edge bounds the search,
and the taps descend strictly below −10. A rightmost difference
persists under Rule 30 in the moving frame. Consequently the raw
cell at `tap(k)` toggles over every interval of `P(k)` openings
contained in the marked trajectory.

Read a single snapshot `x` by starting with
`r = (−x[−7]−2x[−8]−4x[−10]) mod 8`.
For each additional bit in increasing order form

```
b = x[tap(k)] XOR age(r)[tap(k)]
r = r + P(k)·b
```

The result after `k` additional bits is the current age modulo
`P(k)`. The mask is fixed by the unmarked orbit and indexed by
already read bits. No date or distance is supplied to this decoder.
Every decoded bit changes on the next opening exactly when all the
less significant bits are one. For example, the first two taps are
−12 and −16 with masks `01001100` and `0001110001001010`, indexed
from zero on the left.

The full row supports any precision chosen at observation. If a
precision is fixed in advance, keep the row through its last tap
and put arbitrary material farther west. Flipping that last tap
alone toggles the highest decoded bit and preserves all lower
digits on every remaining opening. Deeper digits outside the
chosen precision are unconstrained.

## Physical coupling between successive layers

Write `J=tap(k)`, `K=tap(k+1)` and `P=P(k)`. With at least `4P`
openings left, two visits on the same trajectory can be found
among the next `4P`, separated by `P` or `3P`. Rays above `J`
through ray 10 agree, `J` differs, and both visits have the same
bit on `K`. One interval later the two bits on `K` differ.
The same experiment works with two prepared ages and a common
positive distance. The intervening helper cells can differ.

To see why, compare the raw bit on `K` at ages `s` and `s+P`.
Their XOR complements after `P` openings since `K` toggles
after `2P`. At some adjacent ages the XOR must change. If it
changes in the wrong direction, shifting the second visit by
another `2P` reverses it.

On at least one of those visits there is a last tick before the
return with `K+2` low. Flip just `K+1` on that tick. The actual
bit on `K` differs one tick later and at every tick through the
return. If `K+1<J`, this also inverts the decoded bit at `K`
while leaving all less significant bits unchanged. This particular
helper edit need not preserve the full encoding beyond that return.

### A four-tick example

Use age zero and distance one. At tick 64,636 the cells at sites
64,620 through 64,641 are `0101111011101011101011` in increasing
site order. The first two rays are −16 and −15. Flip the second
cell or leave it alone. Four ordinary Rule 30 steps, discarding
one cell at either end per step, give the following words at
sites 64,624 through 64,637.

| Intervention | Return word | Five-bit reading |
| --- | --- | --- |
| None | `01001011111111` | 1 |
| Flip site 64,621 at tick 64,636 | `10001011111111` | 17 |

## Checks and limits

```sh
lake build Rule30.DoubleTapeProbePath
make orbit_fast
python3 -B -m research double_tape_probe_counter 0 2 --couple 0
python3 -B -m unittest discover -s tests -p 'test_double_tape_probe_counter.py'
```

In namespace
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter`,
`load.live`, `Live.advance`, `Live.contact` and `Live.carry` give
the physical trajectory. `Live.read`, `Live.increment`,
`Live.nextBit` and `Band.persist` prove arithmetic and the
single-site write. `Live.coupled`, `load.coupled`, `Live.path`,
`Path.returned` and `Path.helper` prove the two coupling
experiments. Python calibrates the taps on the unmarked strip
and separately replays actual marked light cones.

The geometric input still sets the available number of openings.
The mask decoder is an external observer. These results give a
growing counter and a live countdown on the same trajectory.
Independent changes of both counters under a reusable instruction
controller remain open.
