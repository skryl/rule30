# A permanent halt signal for the fixed eight-phase table

The eight-phase [Track compiler](../overview/README.md) can make
the source repeat a short, recognizable cycle exactly when the simulated
two-counter program halts. Every literal cyclic-tag command has a nonempty
tape, even long after the answer arrives. The same fixed table works for
every finite program and initial configuration.

With either the launch dates or the read dates from the external moving
Queue reader, a listener starting at **any pulse** can detect the answer
without a phase label, a command index or a tape bit. Once the cycle has
begun, it needs at most 61 pulses. This is a statement about externally
scheduled moving observations of Rule 30. It leaves the autonomous
fixed-site detection problem open.

## The table

Use a binary bank of length `N` with final bit zero. Let `P` be the bank
without that last bit. Encode the finite initial word letterwise using
`0 → 10000000` and `1 → 01000000`, and start at phase zero.
For the long appendant, let `Q` encode `P` using `0 → 00100000` and
`1 → 00010000`.

| Phase | Literal appendant | Bits |
| --- | --- | ---: |
| 0 | `001000000000` | 12 |
| 1 | `000100000000` | 12 |
| 2 | `10000000` | 8 |
| 3 | `01000000` | 8 |
| 4 | `000000100000` | 12 |
| 5 | `Q` followed by `000000100000` | 8N + 4 |
| 6 | empty | 0 |
| 7 | empty | 0 |

The fixed Script interpreter has 18 labels and 486 controller letters.
It uses `B = 4096`, `N = 12,885,098,496` and **103,080,788,024 bits**
in the eight appendants together. The two new addresses fit without
increasing this table size. For an n-label two-counter input with registers
X, Y and label L the initial literal tape length is at most

```
103081443328 × (2 × (2^X + 2^Y + 2^L + n × (2n + 5)) + 3).
```

## Why the modified sweeps work

A binary sweep consists of two generations of literal commands. The
starting phase is `4p`. The scan bit q starts at p, flips at every
letter and becomes the next p. These are the emitted binary words.

| p | q | Input zero | Input one |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 1 |
| 0 | 1 | empty | empty |
| 1 | 0 | empty | P |
| 1 | 1 | 0 | 0 |

Start at p = 0 with a binary word of length `M t + M/4` where
`M = 2^(h+2)`. After h+1 sweeps keeping the even positions, p = 1
and the remaining length is `2t+1`. The next sweep emits an initial zero
then t blocks. Each selected bit at original zero-based index `M j + M/2`
contributes either a single zero or the whole bank. The zero emitted just
after a selected one restores the last bit of the bank. This returns p to
zero. In an all-zero word each sweep rounds the length up after halving.
It eventually alternates between the two phases on the single zero.

To absorb the extra leading zero on every live selection, the compiler
reserves two addresses `e = 3n+3` and `f = e+1` for an n-letter alphabet,
recomputing B for an alphabet bound of n+1. With `W = 16B` use frames

```
H = 0^e bank 0^(W−e)
G = 0^f bank 0^(W−f).
```

The initial word is H followed by the original packed body for the new B.
Later words have H, then some sequence of G and bare banks, then the
ordinary body. These extra widths are divisible by every lane stride.
They therefore leave the body's selection offsets unchanged.

For each new address the layout needs only the three entry lanes.
The two live ones have strides `8B` and `16B`, each with offset half
its stride. For stride m the frame supplies `N/m` data positions and
`W/m` trailing zeros. On H the new mandatory zero completes the left
margin. The remaining output reproduces H, some bare banks and G. On G
it reproduces G, some bare banks and G. A bare bank propagates through
the existing padding request. The stop lane at stride `2B` emits all
zeros. The usual body projections survive unchanged, and the two new
addresses preserve the unused final zero of the bank.

Every live selection stays above singleton size, including intermediate
sweeps. A stop selection leaves only zeros. The sweep and literal-command
proofs together show that the phase-zero singleton `10000000` is reachable
exactly in the halt case. It then recurs every 40 commands.

## Detection from intervals alone

In a terminal period the head is high at offsets 0, 10, 20 and 34. For a
stream of launch dates, or a stream of read dates, test each gap modulo
seven for membership in `{0,1,2,4}`. Acceptance implies a real high
on every compiled run. A high at phase 0, 2 or 4 always passes, covering
all four terminal offsets. The [Track clock](../../track/clock/track_clock.py) remembers
twenty flags and reports at gap k when the flags at k−20, k−10 and k
are all set. The report becomes available on pulse k+1, counting pulses
and gaps from zero.

A report implies eventual halting even if it uses a transient high.
For example `P = 010` on `00000` reaches the phase-zero singleton at
command 200. Both date streams yield reports at 210, 220, 260, 300 and
so on. The first uses a high from command 190 before the recurring
phase-zero state. Changing the middle input bit to obtain `00100` gives
a live 184-command loop.

After terminal entry at j, restart at pulse r ≥ j. Reports occur exactly at

```
k ≥ 20  and  (r − j + k − 20) mod 40 = 0.
```

Thus gap 59 is the worst first report, attained at r = j+1. Sixty gaps
suffice and 59 can miss. Starting earlier still detects halt eventually.
No uniform bound is asserted on time to terminal entry. An arbitrary
origin and multiplication of every interval by the same power of two
preserve the result. The input to this listener includes each successive
pulse in the chosen stream. The separate [moving reader](../latch_reader/README.md)
gives retry and erasure results for explicit samples.

## Verification

In `Rule30.DoubleRelay.Bobbin.Track.Latch`, `rules`, `cost` and
`literal_bound` give the literal source. `Fixed.correct` and
`Script.correct` package the permanent-cycle equivalence and physical
moving readings in `Emitter`. `Script.total` and `Script.input_bound`
give the numerical bounds above. `Clock.locked_high`, `Clock.locked`
and `Clock.sharp` certify the terminal offsets and restart bound.
Both interpreters have `timing`, `periodic_timing`, `launches` and
`strobes` theorems.

```sh
lake build Rule30.DoubleRelayBobbinTrackLatchCost Rule30.DoubleRelayBobbinTrackLatchTiming
python3 -m research double_relay_bobbin_track_latch_layout
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_latch*.py'
```

The packed replay uses exact shared binary words and interleaved
projections. On the one-label HALT input with both registers zero it
reaches the phase-zero singleton after five selections and settling,
173 binary sweeps in total. The computed literal command count is
`807629782263742197216363134454351425560`. The replay skips repeated
blocks by arithmetic. The small timing examples execute individual
cyclic-tag commands and reconstruct the external clock. Neither replay
evolves that many physical Rule 30 ticks.
