# A two-cell receiver crosses the generated head ray

On every halting input of the [uniform parity family](../uniform/README.md),
a singleton zero is generated at command M. Its physical head tap
stays low on the moving ray until the incoming signal crosses it.
This happens strictly before the very next command, which empties
the tape.

A diagnostic flip of that one cell at the crossing does both of
the following.

* It prevents **every stationary alarm**, including all later ticks.
* At the original next command the moving clock rejects **every**
  tape at address M+1, including the empty tape.

The same flip on a nonhalting input still leaves the detector quiet.
These claims cover all widths and every label. Every ordinary
simulation uses uninterrupted Rule 30.

This is a [causal test](../../../Rule30/QueueVetoDualResult.lean) on an actual
generated head ray. The signal is still produced by the parallel XOR
chain. It crosses a whole band of cells, with no way to single out a
general queue event. There is still just one opportunity at a date
fixed by width.

## Which cell and when

Use the same n, M, A and Q as the uniform installation. Moving
coordinate i means physical site i + t − s at tick t. In this
version s = −739A − Q − 32. The stationary detector checks sites
0 and 1 for **01** from initialization. A failure of the period-13
rhythm at site zero is an equivalent detector.

Let R = 7A − Q and let d be the actual tap at rank M+1.
It lies in the interval [−4A, −1]. At R the leading three cells
starting at moving coordinate 0 are parity, zero, complement of
parity. An initially blank region extends west to −16A.

After u more ticks, for every u from 1 to 8A, moving cells −2u
and −2u+1 carry two copies of the parity. Thus d is crossed when
u = ceil(−d/2), without any search for d by the installer or sensor.

* **Even.** The actual head is low at R, stays low through the
  crossing, and the next actual command has empty tape at R + 3A.
* **Odd.** The crossing puts a high at d. The actual command M
  occurs later at R + 6A with tape 10 and its head is high.
  A diagnostic at the crossing excludes that original high
  head from every parse at the actual command time.

## What protects the receiving end

Immediately before the arriving pair X,Y, prepare 011 in increasing
moving coordinates. One tick later those three cells carry
1, 0 and the complement of X OR Y. One further tick puts X OR Y
at the first cell. The two western boundary drives are constant
throughout this calculation, so the transmitter stock can be
prepared independently.

The [diagnostic proof](../../../Rule30/QueueVetoDualVeto.lean) works for
either cell of every incoming pair. After one flip at least one
high remains and travels to the OR through the blank region.
The transmitter locks permanently. Without an edit it sends
only on two lows. The first report then occurs at
R + 8A + 2 + 72 + 129·18A.

The [inverse compiler](../../../Rule30/QueueVetoDualSynthesis.lean) uses the
same fixed drives as before plus the two OR steps. The clock
has unit stride, every actual parse and live move is unique, and
the exteriors have periods 533 and one.

## Verification

```sh
lake build Rule30.QueueVetoDualSynthesis
python3 -m unittest discover -s tests -p 'test_queue_veto_dual.py'
g++ -std=c++17 -O3 -march=native native/queue_veto_front.cpp -o /tmp/queue-veto-front
python3 -m research queue_veto_dual --full /tmp/queue-veto-front
```

The optional native replay reconstructs all six head locations
for labels of one or two bits from full rank periods. It then uses
a shorter preparation and 32-tick flight, omitting the long Binary
command schedule. For each label it checks the whole interval at
the head ray, both OR inputs, the transmitter and the stationary
detector. All 64 possible single-cell changes on the incoming
pairs are tested separately per label. The finite detector check
continues 15 ticks beyond the expected report. Infinite quiet
and the actual source schedule follow from Lean.
