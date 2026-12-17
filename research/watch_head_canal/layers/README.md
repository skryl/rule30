# A first generated Queue mark after arbitrarily many generations

The [four-phase parity program](../parity/README.md) and
the stationary **01 at sites 0 and 1** work unchanged for the
following larger family. Start with any of the parity tapes.
Replace each 0 by 0100 and each 1 by 0001. Repeat d times.

Each replacement adds a full generation before the parity
calculation. The four phases consume each quartet and append
its original bit. Every phase-zero read along the way is zero.
A full pass restores the shorter tape, back at phase zero.
All these steps run as actual Queue moves.

For a binary word of length L with H ones, the parity tape has
length M = 8L+4. The expanded input has length N = 4^d M. Let
R = (N−M)/3. The following counts are exact.

| Quantity | Count |
| --- | --- |
| Complete generations through the last write | d+2 |
| Commands through the last write | 4R + 12L + 2H + 6 |
| Nonempty appends before the last write | R + 3L + H + 2 |

On odd H, the last command writes the first marked one.
On even H, it writes zero and the source never marks. In both
cases the stationary alarm is controlled by the written bit on
the highest differing moving tap. The same single-cell
intervention proves activation and suppression independently.

## How the installation obtains a time

Only the raw starting tape enters the encoder for a given extra
separation. It divides the length by four while the current
positive length is divisible by sixteen. This recovers M because
M = 4(2L+1). Read every N/M-th input cell, starting at the end
of the first such block. These literal cells give the parity tape.
For the two final generations use the same sums over original
table entries as before.

The duration of all d preceding generations is accounted for by
one difference of initial and final Queue ranks. If v is the full
input, x the fixed-stride selection, and u the two-generation
duration on x in strobes, the total strobe count is

```
2^(12R) (launch(0,x) + u) − launch(0,v).
```

No layer count, stopping time or list of generated commands is
supplied. The rule still fits the western strip for one selected
time. The certified family has a length-determined structure,
and the construction gives no detector for an unknown stopping
generation in a general cyclic program.

Run `python -m research watch_head_canal_layers 2 1` and repeat with 0. The
two 192-cell starting tapes take 260 and 258 actual commands.
There are 66 and 65 earlier appends. The first report time on the
positive branch needs 810 bits. The replay checks the starting
tape calculation against a separate cyclic-tag run. Complete
ordinary orbits at these times are impractical.

Import [WatchHeadCanalLayersReport](../../../Rule30/WatchHeadCanalLayersReport.lean).
The main results in Sentry.Canal.Latch.Parity.Layers are
`recover`, `generation`, `peel`, `real`, `earlier`, `lastMove`,
`tap`, `contrast`, `exact`, `first`, `diagnostic`, `qualified` and `unbounded`.
