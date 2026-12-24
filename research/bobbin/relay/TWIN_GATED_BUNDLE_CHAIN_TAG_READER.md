# Read the head that the previous step wrote

One Rule 30 row performs a [cyclic tag step](TWIN_GATED_BUNDLE_CHAIN_TAG.md),
retains the new tape and uses its new head to issue the second append
command. The command is a single cell combining two operands. A
four-cell test detects whether the queue is empty after two steps.

`Tag.Reader.fixed` covers arbitrary nonempty input configurations
of the fixed eight-rule source. It proves the second decision and the
two-step test. **The second append is still open.** There is no claim
of unbounded tag execution or eventual halt detection.

## Two operands from the first step

Complement each tape bit before applying the previous sentinel code.
Call this code C. Then C(empty) = 1 and

```text
C(1 · v) = 2 C(v)
C(0 · v) = 2 C(v) + 1
```

For the input head b, tail w and phase r the loader supplies the
ordinary dividend with b unchanged and the bits of w inverted.
The first command table uses complemented appendants. Its second
output is now the code of the next appendant minus one.

If the first output tape is t and the next appendant is u, the
physical registers contain I = C(t) and J = C(u) − 1. In particular
J is positive exactly when u has something to write. The rear
stores the next payload in place of the former phase number.
This can identify distinct phases with identical payloads.

## A three-cell program at the tip

The input has all-zero exteriors. The three sites at −2 through 0
start as `110` if B + 19 is odd and `010` otherwise. The bias B
depends on the program and input length. In the moving frame the
three sites alternate between these states every 15 ticks of the
incoming pulse train.

Define F(k) at tick 313 + 15 B + 15 k, site tick + 1. Its first low is
at k = I. Pair consecutive samples and read the three-site window
at tick 321 + 15 B + 30 a, sites tick − 2 through tick.

```text
waiting(a) = F(2a) AND F(2a + 1)
fire(a)    = leftmost bit of the three-site window
```

If t = c · v is nonempty, set q = C(v). Before q every pair is high
and the window reads `011`. At q the pair first goes low.

| New head c | Next appendant | Window at q | fire(q) |
|---|---|---|---|
| 0 | Any | 011 | 0 |
| 1 | Empty | 001 | 0 |
| 1 | Nonempty | 110 | 1 |

The low pair delimits the entire remaining tape code q on a
30-tick clock. The fire cell is generated before the second sample
of its pair. All reads are ordinary forward Rule 30 cells. Only the
initial encoding uses inverse preparation. No observation drives the
automaton. No constraint is placed on samples after the guaranteed
terminal pair.

## A fixed test through two steps

The following expression uses just four cells, at offsets 15, 30,
38 and 45 from tick 313 + 15 B. It requires no search for q.

```text
NOT F(1) OR ((NOT waiting(1)) AND (NOT fire(1)))
```

The first disjunct detects an already empty tape. Otherwise q ≥ 1.
The second disjunct holds precisely when q = 1 and the next command
appends nothing. This is equivalent to emptiness after the next step,
since q = 1 means the suffix is empty. The empty source state absorbs
further steps.

## Independent replay

```sh
make preload_fast orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_reader 1 1 ''
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_tag_reader
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReaderEnd
```

AVX-512 replay of the compact one-symbol input gave the following
results for initial phase zero. The first two rows share all program
and clock parameters. The fourth row exercises the other operand of
the command with the same generated head as the second row.

| Appendant list | Input | Width | I | Window at q | Empty by two |
|---|---|---:|---:|---|---|
| [1] | 0 | 228,155 | 1 | Already empty | Yes |
| [1] | 1 | 228,155 | 2 | 110 | No |
| [0] | 1 | 255,012 | 3 | 011 | Yes |
| [1, empty] | 1 | 467,874 | 2 | 001 | Yes |
| [11] | 1 | 281,869 | 4 | 110 | No |

The native rows use short programs. The enormous eight-rule case
is proved symbolically. The Lean proof covers arbitrary tail lengths,
including when the second head came from the first append.

## What is missing

For t = c · v, `Reader.nextCode` identifies the required output as
`q + 2^length(v) × (fire(q) ? J : 0)`. Producing that sum as a new physical register
still requires length-dependent alignment, applying the command and
a return path into the next stage. The terminal command here occurs
at a data-dependent time. Its quotient is represented by elapsed
pulses, with no proved conversion back to a reusable register.
