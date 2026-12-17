# A fresh admission every turn at the same head

[Watch two new items arrive](https://rule30.computer/#circuits?demo=growth&mode=wheel&t=206739)

[The first intake](../intake/README.md) captured a returning
signal once. Wheel regenerates the receiver and delivers another
item every **206750 ticks**, indefinitely. The same physical cells
work on every visit. A one-bit intervention at any admission changes
the new item and leaves the waiting one intact. On the ordinary
orbit all writes come from Rule 30.

The queue has two live slots. The number of admissions has no
bound. Those are different measures of memory.

## One complete turn

Start with any n ≥ 0 carrier length and the two initial bits q and b.
The distant Bend switch sets b. The first packet arrives at
U = 68(n+2)+36. Let S = U + 206750k for turn k.

| Offset from S | Site | Event in the two-slot mode |
|---|---:|---|
| 0 | 16860 | Head H |
| 0 | 16863 | Waiting item W |
| 15977 | 1640 | Raw writer for H |
| 16075 | 1733 | Child reads H |
| 194945 | 16856–16863 | Transformed packet carrying W and A |
| 206731 | 16867–16874 | Recoded packet returns eleven sites farther east |
| 206739 | 16863 | W is still present |
| 206739 | 16868 | Active-low arrival, the complement of A |
| 206750 | 16860 | W becomes the head |
| 206750 | 16863 | A replaces W |

The [queue proof](../../../Rule30/ForwardLoomBendWheelQueue.lean) allows
A to be any chosen Boolean function of H and W on each turn.
Two turns later the child at 1733 rereads A. That is a new
physical child at S + 429575.

* A programmed stream can deliver every finite binary word in order.
  The [finite installation](../../../Rule30/ForwardLoomBendWheelInstall.lean)
  supplies zeros thereafter. The chosen word can affect the western
  background. The two settings of the initial switch use the same
  background.
* For A = H XOR dₖ, a fresh control bit dₖ is combined with the
  head at runtime. The XOR of child samples k and k+2 recovers dₖ.
  On a one head, a diagnostic veto at either the writer or child
  flips the arrival. The old waiting bit survives.
* At any turn, setting 16868 to the complement of v eleven ticks
  before the next packet forces the next two child readings to
  be W and then v. All future instructions remain installed.

## How the same port reopens

The [stationary turn](../../../Rule30/ForwardLoomBendWheelTurn.lean) starts
with an ordinary Ivy turn. Its eight-cell packet then travels
eleven sites east. A common 30-cell guide, 0x38b5a low bit first,
converts that packet to a [receiver](../../../Rule30/ForwardLoomBendWheel.lean)
in eight ticks. The receiver word at 16845 through 16867 is
0xb06bc for a waiting zero and 0x3f06bc for a waiting one. Rule 30
itself selects the word. The adjacent incoming bit at 16868 is
free, and so are all cells farther east.

Eleven ticks later the new eight-cell packet is back at the
original address. Its entire western continuation is ready for
the next operation. The [recurrence](../../../Rule30/ForwardLoomBendWheelRun.lean)
proves this for every turn of one infinite orbit.

## Using the port for cyclic tags

A second choice of the four-state map implements the
[restricted cyclic tag machine](../../hidden_tile/ivy_fifo/README.md).
The [source proof](../../../Rule30/ForwardLoomBendWheelTag.lean) covers
every trajectory staying in ε, 01, 1, 11. The child determines
whether the appendant is written. The raw port carries the
newer bit of the resulting tape code.

For m copies of 1 followed by ε and 11, repeated forever,
the input 11 never empties. Its complete [site-zero waveform](../../../Rule30/ForwardLoomBendWheelClock.lean)
repeats from U with period 206750(m+2). Input 1 empties on
turn m+1. The same [five-sample alarm](../../../Rule30/ForwardLoomBendWheelAlarm.lean)
works on both runs, including startup.

At each ordinary tick t compare site zero against itself at
three pairs of offsets. Require three mismatches, at (0,101),
(0,884) and (152905,153006). This reports at the final sample.
The matching start ticks are exactly U + 206750k + 24616 for
empty turns k. No phase or turn counter is supplied.

In the live run, choose any copy turn k, even after many table
cycles. Block just that arrival by setting 16868 high. The
waiting one stays in the queue, every later appendant runs at
its original phase, and the subsequent deletion empties the
queue. The theorem `Reserve.missed` gives every later alarm time.

## Reproduce

~~~sh
lake build Rule30.ForwardLoomBendWheelTag
make orbit_fast preload_fast
python3 -m research forward_loom_wheel --controls --extension 1010100110001
python3 -m unittest discover -s tests -p test_forward_loom_wheel.py
~~~

The fast replay isolates the last 19 ticks and the next ten
Ivy commands. It checks all four inputs and the independent
one-cell change. Lean verifies the complete infinite orbit.

## Open problem

An arbitrarily long sequence of programmed bits and live rewrites
still uses two slots. A universal cyclic tag simulation needs an
unbounded amount of independently writable pending data, with a
detector that stays correct as that storage grows.
