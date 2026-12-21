# The next control cell carries the preceding NOR result

A 1092-ray record uses a live bit b and an independent
data cell d. It produces y = NOR(b,d) and passes y to the next record as
its live bit. An unmodified Rule 30 trajectory runs through all the given
data bits and then continues on periodic zero data. No switch is operated
from outside during that run.

This extends the [inhibit command](TWENTY_THREE_PRIME_COMMAND.md), whose
control always alternated. Here a high data bit clears the control and a
low data bit toggles it. There is one live Boolean register. The finite
data word is read in order and is never rewritten. The construction
does not give unrestricted NOR circuits, unbounded writable memory or a
simulation of the five-rule Bobbin source.

## How the result returns

Use the [Prime tile notation](../logic_return/Prime.md), in increasing
ray order. The same input-dependent tile X is used in every record.
It is `01` for d = 0 and `2` for d = 1. At the two-tick launch phase
these differ in just one raw cell, at offset 521.

| Field | Tiles | Rays | Ticks | Action |
|---|---|---:|---:|---|
| I | `01000002312` | 240 | 168 | Present label 2 + b |
| P | `00020020212` | 240 | 168 | Invert the control |
| A | `2 X 01212112` | 264 | 192 | Expose the pulse and select label 2, 3 or 4 |
| U | `2010020002110212` | 348 | 240 | Send label 3 back as high and either other label as low |

The new return word U adds exactly twenty clock pulses in all three
cases. On labels 2 and 4 its output begins with `2120122121212121212`.
On label 3 it begins with `200202000202`. Both are accepted by I.
The short five-state label 2 alone would not justify the same
single-cell intervention at the next relay.

| b | d | Pulse | Label at the entrance to U | Next control |
|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 3 | 1 |
| 0 | 1 | 0 | 4 | 0 |
| 1 | 0 | 0 | 2 | 0 |
| 1 | 1 | 0 | 2 | 0 |

Starting from a contact at tick T and site z, the raw input is at
(T+9, z−1). The complete pulse is the diagonal trit word
`200212201220` beginning at (T+468, z−201). Its fourth trit's high
bit at (T+471, z−198) equals y. The same value reappears at
(T+777, z−325). This is the **control cell of the next operation**,
since T advances by 768 and z moves left by 324.

## Which prefix reaches the receiver

Use the same weighted formula loader as for the inhibit command.
With program fee F append p copies of `0001011`, followed by two
copies of P. Put p = 23(29+F) mod 54. The baseline B = 29+F+7p is
divisible by 54. After the header of width n, put B/27 low records
and then the data. The input site of dᵢ is −n−1092(B/27+i)−521.
The west background repeats the 1092 low-record cells. The east
background is zero.

For computed score S = 27q+r with 0 ≤ r < 27, the first selected
contact has

```
T = 1092(B/27 + q) + 12r − 2
z = 12r − n − 2
```

The control at this contact is the fold of the first q data bits,
starting from zero and using NOR at each step. The next data bit is
d_q. In particular, a score can select an intermediate state of a
longer chain. At a given record the propagation is always in order.
The formula score changes **when** its marker arrives. The replay
checks candidate times externally and supplies no physical halt signal.

## Monitoring the handoff

When 27 divides the score, station j sits at site x = −n−216−324j.
It uses the same 28-site, 27-tick packet test as the inhibit command.
The incoming control is inverted before that test, so label 2 means a
high incoming value. Label 3 gives a high result. The first
match starts at t = T+768j+455. The cells at (t+14, x+15) and
(t+16, x+16) then give the incoming control and the NOR result.

The optional `--listen` replay scans every tick from zero at every
requested station on one trajectory. It uses only the maximum program
capacity to bound its recording. For the empty formula program and
data `00101` the first five AVX-512 results were

| Station site | First match | Incoming | Result | Label |
|---:|---:|---:|---:|---:|
| −2936 | 7005 | 0 | 1 | 3 |
| −3260 | 7773 | 1 | 0 | 2 |
| −3584 | 8541 | 0 | 0 | 4 |
| −3908 | 9309 | 0 | 1 | 3 |
| −4232 | 10077 | 1 | 0 | 2 |

## Lean proofs

The module prefix is
`Rule30/BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNor`.
The namespace is `SixPulse.Command.Nor`.

| Module suffixes | Results |
|---|---|
| Base, `Run`, `Walk`, `Orbit` | `period` returns the result as the next marker. `sensitivity` checks a single control intervention. |
| `Input`, `Layout` | `Initial.projection`, `input`, `east`, `westSide`, `budget` give literal wiring, fixed exteriors and the expanded program bound. |
| `Read` | `Initial.run`, `handoff`, `influence` cover all visits on ordinary Rule 30 rows, including visits beyond the finite data word. |
| `Bits`, `Scan`, `First` | `Initial.first` and `read` prove the first match at every fixed station when 27 divides the score, including exclusion of all earlier matches. |

## Replay and intervention

```sh
make orbit_fast
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_nor --flip 1
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_nor --listen --count 5
python -m research.bobbin.relay.bobbin_relay_rail_twenty_three_prime_nor \
  --term '~x' 27 --bit x 0 --pins 001 --flip 1
RULE30_PRIME_NOR=1 python -m unittest tests.python.bobbin.test_bobbin_relay_rail_twenty_three_prime_nor
```

The [replay](bobbin_relay_rail_twenty_three_prime_nor.py) runs the
natural trajectory first. In a separate diagnostic run it reverses the
specified control cell and makes no more changes. The subsequent raw
outputs differ exactly until the first high data bit, which clears
either incoming value. This causal comparison concerns the control
cell at the handoff. A trial edit at the earlier pulse cell instead
disrupted the marker sequence.

For the empty weighted program and data `00101`, the first output
is 1 at (7021, −2920). Its returned value at (7327, −3047) controls
the second record. The second output at (7789, −3244) is 0 on the
natural orbit and 1 in the diagnostic run that changed this returned
cell. The third record has d = 1 and restores agreement. The AVX-512
suite also tested all sixteen four-bit words, with each of the first
four controls reversed separately, through six visits.
