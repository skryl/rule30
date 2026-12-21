# A generated count releases a formula bit on a common tick

A [weighted formula program](TWENTY_THREE_PRIME_TALLY.md) computes a
score S. A further formula supplies a Boolean result b. The next
instruction selects either b or the parity of S, combines that bit
with an independent target, and updates the target again. The two
possible values of b depart on **the same tick**. A companion circuit
sends b through indefinitely repeated copies of a 41-ray receiver on
periodic stock.

Lean proofs cover both circuits for every input. Each ordinary run
uses one unchanged Rule 30 orbit. The strobe is sampled by an external
reader. It does not indicate halting.

## Two digits of the generated count

Give the formula for b weight one and multiply every score weight by
four. As in the [inhibit chain](TWENTY_THREE_PRIME_COMMAND.md), remove
the tally's terminal read. Append p copies of the tile word
`0001011`, followed by two copies of `00020020212`. If F is the base
charge of the new formula program, set

```
p = (29 + F) mod 8
B = 29 + F + 7p
i = B/4 + S
```

B is divisible by eight. The marker at the resulting cut n is

```
Q^(4i+b) 2120122121212121212
Q = 200212201220
```

Only the formula structure is used to lay out the initial patch. The
559-ray panel in the [replay](bobbin_relay_rail_twenty_three_prime_release.py)
changes this clock to the six-tick rotation of
[Crystal](TWENTY_THREE_CRYSTAL.md). The outgoing trit sequence at
cut n+559 begins with i+8 periods, then the first 41 trits of another
period, then one of two markers.

```
Period  200212221212222021212212122121221202021222201221
b = 0   02122120
b = 1   12121212
```

The next clock trit would have been 2. Both markers instead begin
with a low nearest ray, the strobe. The second-nearest ray gives b.
The layout starts two ticks into the raw construction to expose the
literal inputs. In ordinary site coordinates define

```
t = 423 + 48i
z = t − n − 557
q = S mod 2
```

Earlier samples of the strobe at the same ray, one per candidate score
from zero, are high. The tick t is independent of the extra formula
result for a fixed score.

## Two writes and a diagnostic

In the finite circuit set the literal selector d at site −n−560 and
target f at site −n−561. Both exteriors are zero. Put
h = f XOR ((NOT d) AND q).

| Tick | Site | Value |
|---:|---:|---|
| t | z | b |
| t | z−1 | 0 |
| t | z−4 | h |
| t+1 | z−1 | b |
| t+2 | z−2 | f XOR (if d then b else q) |
| t+3 | z−1 | NOT (h XOR b) |

The last two events are consecutive values of the same moving ray.
In a separate run, flip only the handed-off bit at t+1, z−1.
The first write changes exactly when d is high. The second write
always changes. The physical run has no intervention.

## Continuing on periodic stock

The other circuit replaces the final three rays and zero western
exterior with one periodic band of 656 cells. This fixes d = 1 and
f = 0. At every positive index k the receiver reads either `2121`
when b is low or `1212` when b is high. The first two raw values
on that ray are the complement of b and b itself.

| Event | Tick | Site |
|---|---:|---:|
| First trit | t+27k | z−1−14k |
| Second trit | t+27k+1 | z−14k |

A single diagnostic change of the handed-off bit reverses later
marker phases. The repeated operation is copying one bit.
The construction provides no independently writable stream in this
periodic mode and no feedback from a second counter.

## Lean proofs and cost

The module prefix is
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayRelease`.
The namespace is `SixPulse.Command.Release`.

| Module suffixes | Results |
|---|---|
| Base module, `Low`, `High`, `Clock` | `transmit`, `low`, `high`, `openAt` convert the input clock and release two bits at its break. |
| `Step`, `Initial`, `Layout`, `Orbit`, `First` | `Initial.projection`, `first`, `run`, `force`, `acts` give the literal inputs, first strobe and both writes with a separate intervention. |
| `WaveBand`, `WaveStock`, `WaveEmit`, `WaveStep` | `Wave.held`, `prepared`, `Active.send`, `Rolling.many` restore the supply and carry one bit through arbitrarily many receivers. |
| `WaveBoard`, `WaveOrbit`, `WaveFirst` | `Wave.projection`, `east`, `west`, `firstStrobe`, `run`, `force`, `reversal` give the signals on ordinary rows. |

Write W for `Tally.work` of the combined program after multiplying
the weights by four. By `Initial.budget` the finite layout uses
at most 1,890 + 12,940 W rays and the strobe appears by
1,359 + 9,156 W ticks. The periodic version has the same strobe
schedule. Its fixed western exterior starts three rays earlier.

## Replay

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_release --term '~y' 1 --bit y 0 --bit x 1 --pins 11 --intervention
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_release --term '~y' 1 --bit y 0 --bit x 1 --relay 32 --intervention
RULE30_PRIME_RELEASE=1 python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_prime_release
```

The examples take b from `~x`, so S = 1 and b = 0. Both give the
strobe at tick 250,359, site −103,575. The finite circuit gives
writes 1 then 0. The periodic circuit gives 0 then 1 and confirms
the 32nd marker at tick 251,223, site −104,023. The optional suite
checks all sixteen choices of q, b, d and f with interventions, and
both payloads through 65 periodic receivers.
