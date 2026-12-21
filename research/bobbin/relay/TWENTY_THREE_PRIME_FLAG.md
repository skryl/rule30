# A generated count sets the next NOR control at a fixed time

The [previous chain](TWENTY_THREE_PRIME_NOR.md) used a score to select
where and when to read a NOR program already running on a periodic
field. Here the physical control **entering the first gate** is high
exactly when the score is zero. Every gate uses an independent literal
and passes its result to its successor. All gate times and sites are
known before choosing the inputs. No probe, rewrite or choice of
starting gate participates in execution.

This construction consumes the score. It has no intrinsic halt signal.
One unbounded count followed by a two-state stream does not simulate
an unbounded counter machine. The proof in Lean covers every input and
every subsequent gate index.

## How the pulse count controls the register

Let S equal the score of a [weighted formula program](../logic_return/Prime.md)
plus the number of high input bits in a list of length L. Multiply the
program weights by five. Write W for the width of its passive fields and
F for their total base charge. Neither depends on the assignment. The
following 578-ray tile words count the additional bits. The two layouts
at the actual initial time differ only at offset 21.

| Literal | Tiles | Pulses added | Output state |
| --- | --- | ---: | ---: |
| 0 | `0 01 041011132101110022212` | 31 | 2 |
| 1 | `0 2 041011132101110022212` | 36 | 2 |

After a 36-ray header, the formula program and the L records, the
machine has J + 5S pulses at ray N, with J = 1 + F + 31L and
N = 36 + W + 578L. Consume J and leave the input-dependent part alone.

Use three copies of the [reset and six-count switch](../logic_return/Prime.md)
followed by the carry adapter `010000`. Each reset takes 132 ticks.
Each switch takes 184 ticks. Together with the 60 ticks for the adapter,
the total is 1,008 ticks, or 84 whole periods of Q. The first switch
saturates every positive multiple of five to five. The repetitions
retain this result. The carry is high at zero.

Set K = J + 84. Use [one shield](../../general/complexity/SHIELD.md)
of 168K rays. It consumes 108K more ticks and decouples the following
literals from the inverse preparation. The total so far is 120K ticks.
This use of one shield costs linear space and time in the expanded
program. Repeating the same installation after every operation would
incur the [previous timing problem](../../general/complexity/WINDOW.md).

The passive equalizer is `00310000003100132100411040010212`. It takes
754 rays. The inverter `00020020212` takes another 240. The unequal
gains cancel the remaining count difference.

| S | Count at shield exit | Carry | Equalizer gain | State | Inverter gain | NOR control |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 46 | 2 | 14 | 1 |
| Positive | 5 | 0 | 41 | 3 | 14 | 0 |

Both paths take 60 more periods. The initial row starts two ticks into
the raw construction to expose the literal pins directly.

## Physical schedule

The first gate begins at T = 120K + 718 and ray R = N + 1458 + 168K + 994.
For j starting at zero write t = T + 768j and z = T − R − 324j.
Each step has the following observable events on the same Rule 30 orbit.

| Event | Tick | Site |
| --- | ---: | ---: |
| Data bit d | 0 | −R − 1092j − 521 |
| Control b | t + 9 | z − 1 |
| Result NOR(b,d) | t + 471 | z − 198 |
| Same result entering the next gate | t + 777 | z − 325 |

After the finite program, a fixed period of 1,092 cells supplies low
data forever. The opposite background is zero. A separate diagnostic
may invert the control once. That changes successive results exactly
until the next high data bit, which forces both results low.

## Lean proofs and cost

The module prefix is
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlag`.
The namespace is `SixPulse.Command.Flag`.

| Module suffixes | Results |
|---|---|
| `Count`, `Balance` | `add` and `balance` give the literal counter and the two equalizer paths. |
| `Active`, `Reserve`, `Stock` | `test`, `aligned`, `deliver`, `historyAt`, `start` give the destructive zero test, the common history and the exact supplied suffix. |
| `Stem`, `Lead`, `Pins`, `Layout` | `launch`, `literal`, `input`, `projection`, `east`, `westSide` establish a single initial board with fixed backgrounds. |
| `Read` | `decision`, `run`, `handoff`, `influence` give raw cells on ordinary rows, causal reuse and the separate intervention. |

Let A be the original expanded `Tally.work` and D the number of supplied
NOR data bits. By `budget` the initial patch length is at most
16,768 + 704,780 A + 5,786 L + 1,092 D. The first gate starts by
10,918 + 457,200 A + 3,720 L. The work measure charges the compiled
formula structure and unary weights.

## Replay

The small example has L = 3, T = 22,078 and R = 34,126. All eight count
assignments were replayed with data `001` and a separate intervention at
the first gate. The first result is the OR of the three inputs. The
second result is its complement. The high third data bit resets the
control. Comparing entire rows checks that each high input changes only
its assigned site. The weighted example uses S = 1 − x. Both x values
give T = 1,485,118 and R = 2,289,138.

```sh
make orbit_fast preload_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_flag --count-inputs 001 --pins 001 --flip 0
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_flag --count-inputs '' --term '~x' 1 --bit x 1 --pins 001011
RULE30_PRIME_FLAG=1 python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_prime_flag
```
