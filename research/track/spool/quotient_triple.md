# Three local write events and the fourth head

A new receiver carries the same initial [charge](quotient_charge.md)
through three steps. All three control sites, the three events, and
the next literal bit arise during one ordinary Rule 30 orbit. No
intermediate input reload is used. The signal travels on rays that
move one site to the right per tick.

The source cycles through two singleton appendants, first `1` and
then `0`. It deletes one head per command, appending the selected
symbol only when the deleted head was 1. After the paired opening
sweep, let the generated word be `b d e w`. The queue after three
more commands is `w`, followed in order by `1` if b, `0` if d and
`1` if e. When w is nonempty the next actual head appears as a raw
cell at the third event.

## Local tests

Start the [weighted source](quotient_pace.md) at seam 0. At tick
`t`, let `k` mean site `t − 433`. Every offset in this section
is relative to k at the tick being sampled.

1. Find the first 10-tick word `0100011111` or `1111110000`,
   oldest bit first, in the OR of sites +5 and +6. Its final tick
   is R. At R, site +6 equals NOT b and +4 equals NOT d.
2. Starting at R, find the first tick with +4 low or +12 high.
   This is S. Site +1 is e at S+1 and NOT e at U = S+2.
3. Starting at U+4, use the current +1 and +2 followed by +3
   from four ticks earlier. The first triple in `001`, `010`,
   `111` marks V. At V, site +0 contains the low bit of the
   remaining suffix, which is its first symbol if nonempty.

The tests have fixed size and require no input length, phase
calculation or predicted arrival time. A separate numerical reader
uses the length and time V to display the full stored queue.

## Timing, encoding and interventions

The receiver has a 264-site section of period 1088 and a five-site
strip of period 8704. Both initialize from a public baseline A.
Let q be the little-endian value of w. The [same weighted bank
as before](quotient_charge.md) uses weights 1, 32, 64, 128 and
successive powers of two.

```
T = 146 + 68 A + 1088 d + 2176 e + 4352 q
R = T + 180 + 68 b
S = R + 1 − d
U = S + 2
V = U + 4 + 2 e
```

At T the generated first head appears at physical site T−156.
Clearing it on a 1 path advances the first arrival by 68 and
gives the same 21-site active output as the 0 path. A one-cell
edit of the second mark at R changes S by one tick. The proof
for that edit ends at S.

A stronger intervention is available at U. Set only site +1
to NOT g, where g is the desired third choice. This changes
the first hit V to U+4+2g. The untouched run has g = e. Even
after an edit the raw fourth head at V is still correct. For
both runs the timing value is

```
N = V − 332 − 68 A
  = 4352 q + 2176 e + 1088 d + 68 b + (1 − d) + 2 g.
```

Take the known suffix length in bits from `floor(N / 4352)` to
recover w with trailing zeros. The parity of `floor(N / 68)`
identifies the first append. Even N selects the second append.
The parity of `floor(N / 2)` selects the third. The old d and e
slots are ignored.

## Full orbit replay

```sh
make orbit_fast
python -m research.track.spool.quotient_triple 1101 --run
python -m research.track.spool.quotient_triple 1101 --run --flip
python -m unittest tests.python.track.test_track_spool_quotient_triple
```

For `1101`, T is 1098006 and R and S are both 1098254. The
unedited orbit yields V = 1098260 and queue `110`. Flipping just
the third control yields V = 1098262 and queue `1101`. The
fourth literal is 1 in both runs. The replay checks the local
tests during the active interval. Lean establishes that the first
pattern is absent throughout the preceding idle interval.

## Proof map and boundary

All modules use the prefix `TrackSpoolQuotientDelayPaceTriple`.

| Suffix | Main result |
| --- | --- |
| `Check`, `Cold` | Open-boundary flight certificates and the two idle cycles |
| `Route` | First write, one-cell clear and the 21-site joint output |
| `Gate` | Second and third local gates, including the third intervention |
| `Board` | One initialized row, three writes and a raw fourth head |
| `Sign` | Fixed local signatures and uniqueness of the three event times |
| `Source` | Exact three-command source equivalence, changed queue under the third edit and the next appendant choice |

The next action is selected if a fourth original bit exists.
No re-entry theorem lets these outputs drive the same receiver
again. The numerical layout has stale slots and the bank cost
grows exponentially. This remains a restricted demonstration
of cyclic tag operations. Universality and a stationary physical
halt signal for a universal program remain open.
