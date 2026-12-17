# Three successive remote writes with a joint causal test

Change one input bit on the [eight-tick clock](../../quick/clock/README.md).
Sites 1 through 5 initially read `111a1` in order of increasing
position. All sites farther east start at zero. Either initial row
runs forever by Rule 30 alone.

Three distant sites receive successive generations of the bit.
The first two returns control the time of an instruction at a
stationary receiver. The third controls the word read at sites
−1 through 1. A single change at **any** of the three distant
sites reverses that last reading. This is a stronger test of
composition than testing [one trip at a time](../lamp_hop/README.md).

## The two unedited histories

The [natural theorem](../../../Rule30/LampCourierResult.lean) gives
the following observations on the full trajectories.

| Tick | Location | Input 0 | Input 1 |
| --- | --- | --- | --- |
| 1 | Accepted command at site 5 | 1 | 0 |
| 15 | Gate at sites 0 through 2 | 000 | 001 |
| 21 | Site 25 | 1 | 0 |
| 209 | Accepted command at site 5 | 0 | 1 |
| 223 | Gate at sites 0 through 2 | 001 | 000 |
| 535 | Site 331 | 0 | 1 |
| 3,193 | NAND of sites 3 and 4 | 0 | 1 |
| 3,199 | Gate at sites 0 through 2 | 000 | 001 |
| 3,200 | Two copies at sites 1 and 2 | 00 | 11 |
| 7,712 | Site 4,514 | 1 | 0 |
| 39,638 | Word at sites −1 through 1 | 111 | 110 |

Each command at site 5 satisfies the [enable test](../lamp_miss/README.md)
using fourteen other sites. A gate reading of `000` delays the
next instruction until ten ticks after the gate. On `001` it
starts two ticks after the gate.

The [growth proof](../../../Rule30/LampCourierPlain.lean) puts the
rightmost one at site 5 plus the ordinary tick. At launches 1, 209
and 3,200 the rightmost ones are at 6, 214 and 3,205. The three
destinations lie strictly farther east, so they are still blank
at launch. Sites 331 and 4,514 change on receipt for both inputs.
Site 25 changes on receipt for input 1. For input 0 it holds one
on both ticks 20 and 21.

## Separating cause from agreement

On separate copies flip just the sending cell. The
[leading difference](../../../Rule30/LampCourierFlight.lean)
moves exactly one site east per tick by the western XOR in Rule 30.
After 20 ticks the first distant cell equals its sending bit.
After 326 ticks the second also equals its sending bit. The third
receives the complement of the NAND output on site 2 after 4,512
ticks. These claims hold for either value assigned at launch. The
tests at the sending cell stop at the corresponding arrival.

Now leave the launches alone. On comparison runs, independently
keep or flip the three **remote** cells at their listed arrival
times. These three choices apply to one evolving history, with
no restoration between choices. Let the resulting bits at sites
25, 331 and 4,514 be `b`, `c` and `d`. The
[table and switches theorems](../../../Rule30/LampCourierResult.lean)
cover all sixteen possibilities for `a,b,c,d`.

| Observation | All histories |
| --- | --- |
| Arrivals before any local change | `¬a`, `¬b`, `¬c` respectively |
| Gates at 15, 223 and 3,199 | `00a`, `00b`, `00c` |
| Next starts | `25−8a`, `233−8b`, `3209−8c` |
| Word at 39,638 | `11d` |

A first-site flip alone reverses the second and third gates and
the final detector. A second-site flip alone reverses the third
gate and final detector. Flipping only the third site reverses
the final detector. Any two flips cancel at the final detector.
The proof permits other paths of influence alongside the tested
sites.

Each comparison also returns to a clock with indefinitely recurring
commands of both polarities. The three long returns have only been
proved at the displayed dates. These observations do not identify
a first hit, establish an infinite chain of distant returns or
implement a selective halting alarm.

## Verify

```sh
python -m research.general.lamp_courier.lamp_courier --backend python
python -m unittest tests.python.general.test_lamp_courier -v
lake build Rule30.LampCourierResult
```

The replay samples ordinary cells on whole finite light cones,
including the western clock. It checks all sixteen histories plus
twenty-eight tests of the outgoing bits. The [kernel calculations](../../../Rule30/LampCourierData.lean)
use packed words. The [route proof](../../../Rule30/LampCourierRoute.lean)
connects these words to complete physical rows at each join.
