# Exact cyclic-tag replay of the Track compiler

The default demonstration transfers two units from X to Y, takes the
zero exit, decrements Y once, then halts. It uses the 312 letters per
instruction of [Small](../../../Rule30/DoubleRelayBobbinWeaveCounterSmallCode.lean)
and the actual eight appendants of [Binary](../../../Rule30/DoubleRelayBobbinTrackTwo.lean).
The common substitution word P has 53,687,484,416 bits. The initial
cyclic-tag tape has 2,147,504,750,592 bits. The lengths of the eight
appendants are 12, 12, 8, 8, 12, 429,499,875,332, 0 and 0.

| Array passes | Binary sweeps | Instruction | X | Y |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 2 | 0 |
| 11 | 178 | 1 | 1 | 0 |
| 25 | 404 | 0 | 1 | 1 |
| 42 | 678 | 1 | 0 | 1 |
| 62 | 1000 | 0 | 0 | 2 |
| 64 | 1033 | 2 | 0 | 2 |
| 90 | 1451 | 3 | 0 | 1 |
| 91 | 3247 | empty | | |

One binary sweep takes two literal cyclic-tag generations. The final
row includes the time needed to consume the remaining zero padding.
The replay prints the full 547-digit command count. Its SHA-256 digest
in decimal ASCII without a newline is
`39d6ae78401dab7251411b349f7284083a5d95c9d426f1338fdf99c277a763ed`.

## How the large replay works

[Layout](double_relay_bobbin_track_layout.py) enumerates the controller's
entire finite table, including unused inputs. It computes every lane's
required capacity before reading the initial tape. A single bit of P
is available via `layout.bit(i)` and a bit of any appendant via
`layout.rule_bit(phase, i)`. `source_bit(layout, word, i)` reads a bit
of the actual cyclic-tag tape at a binary sweep boundary.

[The replay](double_relay_bobbin_track_symbolic.py) stores a binary word as
a directed acyclic graph of concatenations, zero runs and repeated copies
of P. At each selection it computes the stride M as four times the largest
power of two dividing the current length. It selects the residue M/2 and
replaces each one by P. A concatenation adjusts the residue by the full
length of its first part. A string of identical copies of P has identical
selected slices because the stride divides the length of P. This enables
multiplication of lengths instead of expanding those copies.

The selector receives the compressed binary tape and the same fixed layout
throughout. The array replay is a separate check. Reading from right to
left, the verifier recovers frame addresses from the zero gaps modulo B/2,
checks their exact widths, checks that shadows match their following cells
and verifies the array after every selection. A final stop selection
leaves only zeros. The replay consumes these by the original even and odd
index sweeps. The simulation covers the cyclic-tag source. It does not
materialize or simulate the corresponding Rule 30 spacetime diagram.

## Exact command dates

[Timing.sweep_cost](../../../Rule30/DoubleRelayBobbinTrackTiming.lean) counts
20n commands for a sweep starting with n bits in phase zero. Starting
in phase four adds 8(N−1) commands for every high input bit, where N
is the length of P. The intermediate generation includes both branches,
so this charge applies even to high bits the second generation discards.

For a selection of stride M the last sweep sees every bit at residue
zero modulo M/2. Its high count is computed directly from the lane
requests. All live lane strides are multiples of M/2. The shared
all-high padding of the odd and before lanes at address zero counts
once. `Timing.exact_clock` and `Timing.reached` prove the command formula
and the resulting literal cyclic-tag state for each legal stride.

## Run

```
lake build Rule30.DoubleRelayBobbinTrackTiming
python3 -m research double_relay_bobbin_track_symbolic
python3 -m research double_relay_bobbin_track_symbolic --full
python3 -m unittest discover -s tests -p test_double_relay_bobbin_track_symbolic.py
```

The `--full` option uses 1280 letters per label for comparison. The
tests include a separate one-letter broadcast controller with B = 16
and N = 139,776. That check explicitly builds all eight binary
appendants, consumes all 17,870,560 cyclic-tag commands of 16 generations
and compares all 6,717,952 output bits with the compressed replay.
