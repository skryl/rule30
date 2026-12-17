# Westbound signals from generated Siren packets

The [Siren compiler](../siren/README.md) emits 0110 when a marked one
is read. A live flag at the head makes an outgoing Rule 30 signal
pass a particular crossing. One changed site on that launch kills
the crossing and switches the full signal test off.

A read-only interpreter can find all launches and test the signal
from two adjacent cells per westward step and a fixed window in the
program header. It requires no queue contents, tap calibration or
list of dates. On a positive run it reads arbitrarily late trains
of 2ⁿ flags on the original unmodified orbit. In each group of four
launches the test gives **no, yes, no, no**. Every positive report
implies an earlier mark. These statements hold for all target
programs and inputs.

The trajectories in the signal are actual Rule 30 cells. Selecting
visits and comparing signals still requires an **external observer**.
It keeps unbounded head positions and can revisit earlier portions of
the space-time diagram. A signal starting between authenticated visits
can be spurious. This gives neither a fixed stationary alarm nor a
proof of weak universality.

## Reading the outgoing pair

Start at a Queue strobe at physical tick t. The high on ray −2
is at site t−2. At each subsequent tick t+u, for u positive, read
in this order

1. the right site t−1−u
2. the left site t−2−u.

Both paths move west at speed one. Number these readings d=1,2,…
and let the first missing high be the cut. Its distance d is exactly
the distance from the original source to the nearest high below it.
For a touch at address j the cut is at the distance of tap j.

In the eastward frame, ray r updates by XOR with the OR of rays r+1
and r+2. A blank interval between source and r holds r unchanged
until the leading edge arrives after ⌈d/2⌉ ticks. At that time the
source influence first forces a complement. A low becomes high,
and the high at the first obstruction becomes low. This proves the
entire streak. Flipping any intervening blank makes that crossing
the first missing high, without changing earlier readings.

## Three new records

Compare each new strobe with the current record. Replace the record
when the outgoing pair stays high through its predecessor's cut.
Ties lose. On the third replacement, measure the elapsed **ordinary
ticks** from the start modulo seven. Accept residues 3, 5 or 6.

Here P is the fixed Queue strobe period and J=2ʲ is used only in
the proof. Each entry in the middle column is a cumulative delay
in units of PJ.

| Starting tape | Record times | Accepted |
|---|---|---|
| empty | 1, 3, 7 | no |
| 0… | 1, 3, 11 | no |
| 1 or 10… | 1, 9, 25 | no |
| 11… | 1, 9, 73 | yes |

The nearest lower high is at level k exactly when the stream index
has k trailing binary zeros. Its next strict record occurs 2ᵏ strobes
later. Substituting the Queue launch index J(B(w)+1), with
B(bw)=4+2b+8B(w), gives the table. Multiplication by two permutes
the residues 3, 5 and 6 and separately preserves their complement.
Both P and J are powers of two.

To recover the launch sequence, feed the missing highs to
[Echo](../../compass_queue/echo/README.md), in order below ray −2, and retain its
ordinary upper header window. This preserves each touch and hence
all paired comparisons, return choices, end searches and copied
delays. The lower cells past a cut can be different from their
original values. Echo never needs them. Only the main launch head
can report a signal.

## A causal crossing

For a head starting with 1, inspect the streak starting 9PJ ticks
later. At distance d of tap j+4, the leading edge reads the second
bit exactly. In the 11 case the cut lies farther away, at tap j+6.
Changing just the launch cell on ray −2−d makes the upper band
through that cell identical to a legal 10 launch. All lower cells
are left alone. The entire third-record decision for 10 only uses
that upper band. The edited delay becomes 25PJ and the one-site
crossing switches from 1 to 0. The proof makes no assumption that
the edited full row codes a legal queue.

## Direct replay

For a manageable raw orbit, use the actual one-rule Queue whose
appendant is 0110. Starting from 1, this rule generates a flag and
every complete flag produces two more. Its header gives P=32,768.
The full marked-program compiler has a much larger header. Its
unbounded result is proved symbolically in Lean.

The interpreter found the following visits without receiving their
times. The third-record column is measured relative to each launch.

| Tick | Live tape | Third record delay | Signal |
|---:|---|---:|---|
| 0 | 1 | 819,200 | no |
| 651,198,464 | 0110 | 2,883,584 | no |
| 651,984,896 | 110 | 153,092,096 | yes |

Changing site 651,984,851 at tick 651,984,896 on a diagnostic branch
changes the bit at site 670,859,241 at tick 670,859,286 from 1 to 0.
The edited third record arrives after 52,428,800 ticks and is rejected.

The C++ driver evolves a 128-site moving suffix with an all-zero
eastern exterior. That restriction is exact because each updated ray
only depends on itself and the two higher rays. It visits every
ordinary tick. Python reads the outgoing paths from these strobe
rows, runs the interpreter and checks all measured cuts against the
independent nearest-high criterion. The small tests also compare
the samples against ordinary expanding light cones.

```sh
c++ -O3 -std=c++17 native/compass_siren_wake.cpp -o /tmp/siren-wake
python3 -m research compass_siren_wake --runner /tmp/siren-wake
python3 -m unittest discover -s tests -p test_compass_siren_wake.py
lake build Rule30.CompassSirenWakeRun
```

The Lean namespace is `Rule30.Rotor.Front.Pair.Compass.Siren.Wake`.
[Wake](../../../Rule30/CompassSirenWake.lean) proves the front and its position.
[Clock](../../../Rule30/CompassSirenWakeClock.lean) proves the three-record test.
[Train](../../../Rule30/CompassSirenWakeTrain.lean) gives the exact pattern on
generated trains. [Edit](../../../Rule30/CompassSirenWakeEdit.lean) proves the
single-site intervention. [Echo](../../../Rule30/CompassSirenWakeEcho.lean)
authenticates the visits. [Run](../../../Rule30/CompassSirenWakeRun.lean)
combines them in `alarm`, `runs` and `causal`.
