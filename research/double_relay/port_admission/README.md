# Two writes survive an arbitrary older tail

Start a cyclic tag queue with **abD1**, where a and b are independent
bits and D is any binary word of length r. The first rule admits
**A = 0** on a high a. The second admits **B = 0010** on a high b.
Both writes go behind every symbol of D and the older 1. Rule 30
retains both choices while D passes through the stationary port.

After any selected older symbol two separate single-cell interventions
can remove just A or just B. The measured older digits remain identical.
The same detector at the same place reports the surviving payloads in
FIFO order. The ordinary orbit needs no interventions.

## The source rule cycle

There are r + 9 source turns. The first two appendants are A and B.
The next r are empty and consume D. The older 1 then appends a final
1 behind the admitted words. The resulting queue is one of four
payloads. Read its high positions from zero.

| ab | Waiting writes | Payload | High positions | Last high |
|---|---|---|---|---:|
| 00 | ε | 1 | 0 | 0 |
| 10 | 0 | 01 | 1 | 1 |
| 01 | 0010 | 00101 | 2, 4 | 4 |
| 11 | 00010 | 000101 | 3, 5 | 5 |

The 11 payload distinguishes order. Reversing A and B would give
001001, with high positions 2 and 5.

The last six source phases use the final column above. At positions
2 and 3 the appendant is empty. At position i in {0,1,4,5}, use the
pair ab whose last high is i. The appendant consists of 5 − i zeros,
the pair **(b, !a)**, r more zeros and a 1. Only that pair can encounter
a high there. Every branch uses up the first 5 − i zeros by the end
of the round. The next round has a fresh pair and an older tail of
r zeros. The four pairs cycle forever in the order 11, 10, 00, 01.

The source program depends only on r. The first pass over D uses
the actual input digits. After that a single physical command cycle
repeats. No command depends on a, b or the round's pair. In Lean,
`ordinary`, `reached`, `behind`, `emitted` and `faithful` give the
source orbit and all observed heads.

## What crosses the station

Each pair and D share the same site convention as the
[stationary port](../port/README.md). For fixed D all four inputs
agree outside −2 through 31, and they have the same periodic exteriors.
The initial table is the identity. There are P = 4r + 9 returning
packets per round, with all offsets measured from the first answer.
The first answer is packet zero.

* Packet n is written at tick **6566n + 663**. Its top bit is at **−301**.
* The same packet determines a fixed Flash word beginning at **−4904**
  at tick **6566n + 1118**. Label zero signals a high payload digit.
* The answer reaches sites **−2, 7, 18, 27** at tick **6566(n + 1)**.
  All cells below −2 agree across all four choices at every return.

The first two top bits give a and b. For the j-th older digit d,
counting from zero, the four packets beginning at offset 4j + 2 read

```text
a,  a XOR d,  a,  b
```

The first two readings recover d. The next two recover both decisions.
The four nonzero labels realize the invertible maps. The six payload
phases begin at offset 4r + 3. At each one only one pair has a high.
Its label becomes zero, and the next fixed instruction recovers that
pair from the phase. Thus the detector can report a high without
losing either decision.

The physical detector compares a single 4450-cell word at **every tick**.
For every round k, its hits are exactly

```text
6566(Pk + 4r + 3 + i) + 1118
```

for the high positions i of the actual pair. No header, older symbol,
padding or interval between reports causes an extra match. `detect`,
`fifo` and `signalAt` give the all-time and source laws. Reading an
older digit from the two pins uses scheduled samples. The detector
itself needs neither the schedule nor an external queue update.

## Independent interventions after the older read

Start from 11. Choose round 4k and any older index j less than r.
Let N = 4Pk + 4j + 4. In separate runs, flip just **−301** after the
older digit has been read.

| Edit tick | Effect | Payload | High positions |
|---|---|---|---|
| 6566N + 663 | Remove A | 00101 | 2, 4 |
| 6566(N + 1) + 663 | Remove B | 01 | 1 |

The edited digit reaches site 7 after 5903 ticks. At the next crossing
boundary both candidate queues have the same unconsumed older suffix
before the retained writes. All later command cells below the station
remain common. `pin`, `held`, `nextEntry`, `unchanged`, `changedSignal`
and `detectAfter` prove these claims including all later rounds.

For D = 1 the baseline reports at ticks **66778, 79910** in round zero.
The edit at **26927** changes them to **60212, 73344**. The edit at
**33493** instead gives just **53646**. All three runs read the older 1.

## Scope and replay

There are two independent admission choices. The older tail has
unbounded input length, and r sets the rule count. The construction
does not accumulate an unbounded number of pending choices. Every
source path here stays nonempty, and the detector reports data only.
For each fixed D the input patch plus western period is bounded by
46 + T + 2^(2T) with T = 6566(1 + 2P).

Import `Rule30.DoubleRelayAdmissionReach`. Names above are relative to
`Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission`.

```sh
lake build Rule30.DoubleRelayAdmissionReach
make preload_fast orbit_fast
python3 -m unittest discover -s tests -p test_double_relay_port_admission.py -v
python3 -m research double_relay_port_admission 1
python3 -m research double_relay_port_admission 1 --remove A
python3 -m research double_relay_port_admission 1 --remove B
python3 -m research double_relay_port_admission 010 --remove A --index 1
```

Python builds the commands from the older word and the requested
horizon. It measures all return packets, the station, and every fixed
detector event before comparing with ordinary cyclic tag steps.
