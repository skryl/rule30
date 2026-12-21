# A generated score bit controls the next command

A 744-ray period advances a live bit, uses it with one
independent input cell and returns the bit toggled. The starting row
contains a finite sequence of inhibit bits, followed by a fixed periodic
supply with the inhibit cleared. The east exterior is zero. Every
unmodified replay below uses one ordinary Rule 30 orbit.

A [weighted formula program](TWENTY_THREE_PRIME_TALLY.md) computes the
score S. Write S = 18q + r, with 0 ≤ r < 18. At the selected contact the
control b equals q mod 2. The inhibit d is the q-th bit, counting from
zero. In each subsequent operation b toggles and the next bit supplies d.
The raw output is high exactly for b = 1 and d = 0.

| b | d | Additional pulse | Next five-state label |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 2 |
| 0 | 1 | 0 | 2 |
| 1 | 0 | 1 | 3 |
| 1 | 1 | 0 | 4 |

## Three fields

Use the [Prime tile notation](../logic_return/Prime.md). Write the fields
in increasing ray order. Apply the two-tick phase shift to make the inputs
literal.

| Field | Tile word | Width | Delay |
|---|---|---:|---:|
| Relay | `01000002312` | 240 | 168 |
| Command | `2 X 01212112` | 264 | 192 |
| Return | `00020020212` | 240 | 168 |

X is `01` when d is zero and `2` when it is one. The two settings differ
only at ray 281 of the whole period. At local tick 9 the cell on ray 10
contains b. The relay emits the marker of label 2 or 3 according to this
bit. The first 190 rays of the command then emit 11 pulses, plus one
precisely when the control is high and the inhibit is low. The extra
pulse is the complete trit string `200212201220`. The raw output at
local tick 303 on ray 429 is its fourth trit's high bit. The rest of the
command compensates the delay and returns the label in the table at
tick 360. The return field recovers the next control marker by tick 528.
Changing the one control cell in a separate run reverses the control
for subsequent visits, including visits after the input list ends.

## Position of the selected command

Omit the tally's terminal read. For a program fee F add p copies of
`0001011`, then two return fields. The count before the first relay is
B + S, where

```
p = 5 (29 + F) mod 36
B = 29 + F + 7p
```

Thus B is divisible by 36. Set the first B/18 inhibit cells low before
installing the finite list of inputs. The initializer uses F and the
program structure alone for this alignment. Let n be the width up to
the first relay. The raw position of input j is −n−744(B/18+j)−281.

Each period traverses 744 rays in 528 ticks. The 216-tick difference
is 18 clock pulses. At contact index j after selection define

```
T = 744(B/18 + q) + 12r − 2 + 528j
z = 12r − n − 2 − 216j
```

The control occupies site z−1 at T+9 and the raw result occupies z−126
at T+303. The [replay](bobbin_relay_rail_twenty_three_prime_command.py)
requests all possible arrival windows before it inspects the orbit. An
external reader finds the first departure from the pulse clock. The
address and time are used to check the result. There is no intrinsic
halt detector here. The finite inhibit list is installed at launch.
This five-state register does not simulate the five-rule Bobbin source.

## Listening without a supplied contact time

When 18 divides S, each command j has a local signature. Install a
separate fixed monitor at site x = −n−144−216j. Begin the same test
there on each tick t, including tick zero. At offset i read
the two cells at x+i and x+i+1 on row t+i. The trit is 2 if the first
cell is high. Otherwise it equals the second cell. Look for these
three prefixes, where Q is the 12-trit pulse above.

| Prefix | Control | Output | Label |
|---|---:|---:|---:|
| `0 Q 21` | 0 | 0 | 2 |
| `0 Q Q 21` | 1 | 1 | 3 |
| `0 Q 2001` | 1 | 0 | 4 |

All tests use the same 28 sites over at most 27 ticks. The first match
at each monitor starts at T+287 with T as above for that j. Its cell at
t+14, x+15 is the complement
of b. When b is high, the cell at t+16, x+16 is the raw output. The
monitor imposes no condition on later matches. In particular, it is
an external first-response reader.

With one term `~x` of weight 18 the entire listener stays at sites
−377834 through −377807. AVX-512 replays sampled that patch on every
tick up to the assignment-independent time bound, with no intervention.

| x | Inhibit bits | First start | Control | Output | Label |
|---:|---:|---:|---:|---:|---:|
| 1 | 10 | 919869 | 0 | 0 | 2 |
| 1 | 11 | 919869 | 0 | 0 | 2 |
| 0 | 10 | 920613 | 1 | 1 | 3 |
| 0 | 11 | 920613 | 1 | 0 | 4 |

A single AVX-512 run also scanned 31 stations from tick zero for the
empty formula program and inhibit word `100111010001`. It recovered
all 31 expected reports, including 19 responses beyond the supplied
word. The station displacements span all 31 possible starting offsets
because gcd(216,744) = 24.

## Lean proofs

The module prefix is
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarry`.
The suffix `Contact` proves the earlier shifted score intervention,
`SixPulse.Input.acts`. The command series uses the namespace
`SixPulse.Command` and the following modules.

| Module suffixes | Main results |
|---|---|
| `RelayPin`, `RelayHold`, `RelaySwitch` | `signal`, `restore`, `select`, `toggle`, `store`, `relay` for the local fields |
| `RelayRun`, `RelayAddress` | `Ready.repeat`, `Waiting.arrive` for indefinite propagation and the selected address |
| `RelaySetup`, `RelayInput`, `RelayLayout` | `Start.projection`, `input`, `budget`, `westSide`, `east` for literal initial sites and fixed backgrounds |
| `RelayView`, `RelayOrbit` | `Start.run`, `control`, `force`, `acts` for all ordinary outputs and the separate control intervention |
| `RelayScan`, `RelayStation`, `RelayFirst` | `Start.first` excludes every earlier match at every station when 18 divides S. `Monitor.localPatch`, `cells`, `label` justify reading the signatures. |

The input size bound in `Start.budget` uses the expanded formula
program's work measure. It allows one additional 744-ray record per
supplied inhibit bit. All propagation and first-match statements quantify
over every natural index j, including indices beyond the finite list.

## Reproduction

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_command --intervention
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_command \
  --term '~x' 18 --term '~y' 1 --bit x 0 --bit y 1 --pins 001 --intervention
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_command \
  --term '~x' 18 --bit x 0 --pins 10 --listen
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_command \
  --listen --count 31 --pins 100111010001
RULE30_PRIME_COMMAND=1 python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_prime_command
```

On AVX-512, the weighted program above gave n = 534,072. The first
command read the following cells. Both inhibit words agreed except at
input 1. All four assignments used the same formula stencil.

| x | y | S | First output tick | Site | Output on 001 | Output on 011 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 1,300,813 | −534,200 | 0 | 0 |
| 1 | 0 | 1 | 1,300,825 | −534,188 | 0 | 0 |
| 0 | 1 | 18 | 1,301,557 | −534,200 | 1 | 0 |
| 0 | 0 | 19 | 1,301,569 | −534,188 | 1 | 0 |
