# A stationary test after growth and a generated zero

For the cyclic tag system with the single appendant **011**, reading
a zero deletes it. Reading a one deletes it and appends 011. A one
therefore produces two more. The machine halts precisely when the
initial tape contains no one.

A modified [Queue](../overview/README.md) encoding has an exact stationary
alarm for this program on **every finite input**. The fixed test is
01 at sites 0 and 1. One may prescribe any number of growth commands
before the selected append and any minimum extra wait. For each tape
width all inputs share the same designated tap, capture tick and
possible first alarm tick.

* On a tape containing a one the chosen append reaches the old end,
  writes 011 and leaves a zero there. The same tap distinguishes
  that generated zero from the old end. The stationary alarm stays
  silent forever.
* On a tape of zeros the physical Queue reaches an end event. The
  stationary alarm eventually fires.
* A second choice of capture time gives a Boolean output of full
  algebraic degree on any number of independent literal input bits.
  A fixed final one may be added, so **every** branch can grow, write
  and read back before that output.

The preselected number of commands can be arbitrarily large. This
theorem gives a family of finite preserved portions of a growing
calculation. A single board with an indefinitely extensible controller
and an alarm after an unknown computation is still missing.

## One tap, two roles

Write $m$ for the length of the physical tape and $r$ for the number
of previous growth commands. Each 011 extension advances the end by
three symbols. Each symbol occupies three address levels. The selected
slot, tap and half-period in strobes are

$$
j=3(m+3r), \qquad k=j+2, \qquad H=2^k.
$$

One strobe lasts 4,096 Rule 30 ticks. The moving half-line starting
at the chosen tap is a translation of the original Queue for all
time. The [stationary reader](../station/README.md) replaces
the part on its left. The prepared left patch depends on the input.
At capture **every site strictly left of the selected cell** has
the same value on all inputs of this width. Changing only that cell
at capture reverses the future detector outcome. This last experiment
is a diagnostic. The ordinary executions have no interventions.

On a live input the proof follows $r$ appends, counting a net gain of
one stored one per append. The next one triggers a search which reaches
the old end at clock $H$. The final tap there is one. After the
extension, following the physical pop tests through the surviving
symbols reaches 011. Its first zero uses this same final tap and finds
it zero at clock $110H$. Indeed 011 has Queue body 436, so its launch
is $437\cdot2^j$ and the zero test takes $3\cdot2^j$ more strobes.
At $111H$ the tap is one again. The common capture occurs at or after
$112H$ strobes from launch.

The pop chain may enter another search. Its certified prefix runs
through the generated zero. No claim is needed about further taps
on the replaced side.

## Two literal input bits

For two bits and $r=0$ the compiler finds a single unchanged copy.
Tap 8 is on ray −32 in the original board. Here all times are ticks
since installation. On 00 the first event column shows the empty
test. The other rows show the search for the old end.

| Input | End test | Generated zero read | Bit at tick 117,579,776 |
|---|---:|---:|---:|
| 00 | 897,024 | — | 1 |
| 01 | 831,488 | 115,126,272 | 0 |
| 10 | 888,832 | 115,183,616 | 0 |
| 11 | 823,296 | 115,118,080 | 0 |

The bit at capture is NOR. It is routed to a stationary decision by
the same loader on every row. A separate numerical check of all 512
clock phases sees all 16 Boolean tables on this pair of literal bits.

With one input bit and one preceding growth command, 1 becomes 011,
then 11, then 1011. The second append reaches slot 12. Tap 14 is on
ray −48. The old end test occurs at tick 67,080,192, the generated
zero read at 7,381,946,368 and capture at 7,516,196,864. The native
check covers the 134,217,728-tick period of this retained strip.

## A common phase for every width

Take a logical block of length $n$. The empty input is represented by
one zero. Let $Q=8^n$. Use a mask of $h$ bits. At position $i$ put
either a literal copy of the block or $n$ zeros. With
$D=\sum_i \mathrm{mask}_i Q^i$, the launch time differs from that of
the all-zero tape by

$$
D\left(2\sum_{a=0}^{n-1} w_a8^a\right).
$$

The mask is nonempty in the sense that at least one bit is set.
Every nonzero input now gives a positive multiple of $D$, with
multiplier below $2Q$. This encoding preserves whether the source
halts. The extra zeros and copies may change its intermediate states.

Why is such a mask and a common time always available?

1. For each base $Q\ge2$ and desired length there is a finite number
   $h$ of digit positions such that **any** two-coloring of the natural
   numbers has a monochromatic arithmetic progression of that length
   with nonzero step $D$ made of digits zero and one in those positions.
   The Lean proof uses the color-focusing argument for van der Waerden's
   theorem. Adding a step uses fresh high digits, leaving the previous
   low digits intact. The width $h$ can be fixed before the coloring.
2. Choose length $2Q+1$. Now choose the Queue tap for a tape of $nh$
   bits. Its bare stream colors the clocks by its value. Every $H$
   strobes the color complements. Since $0<D<Q^h\le H$ and $H$ is
   a power of two, some multiple of $D$ is an odd multiple of $H$.
3. A constant run at stride $D$ can therefore be oriented to give a
   one followed by at least $2Q$ zeros. More explicitly, start with
   a monochromatic run of ones, shift it by the odd multiple to get
   zeros, and take the last one before the shifted run. This argument
   works starting from any minimum date.
4. The all-zero input uses this one. Every nonzero input uses one of
   the following zeros. The implementation searches successively
   longer masks and one full period of offsets per mask. Only sparse
   legal phase increments need testing. The progression theorem proves
   that this effective search terminates. Its worst-case cost is large.

## Full degree with all branches live

For unchanged data the launch increments of the $n$ independently
variable bits are $2^{3a+1}$. Let $f$ be the bare tap stream and
$\Delta f(t)=f(t)\mathbin{\mathrm{XOR}} f(t+1)$. Over the two-element
field, $\Delta^{2^a} f(t)=f(t)\mathbin{\mathrm{XOR}}f(t+2^a)$.
Thus parity of the whole truth table at a common date is a shift
of $\Delta^S f$ with $S=\sum_{a<n}2^{3a+1}<H$. But
$\Delta^H f=1$ by the half-period. Hence from any date there is a
date at most $H-S$ later with odd parity. This is the coefficient of
the product of all $n$ inputs. It also gives a witness for each bit
that changing it alone can change the alarm.

Any fixed suffix adds the same launch increment to all inputs.
In particular, appending a final literal one forces the earlier
growth and readback even on the branch with all variable bits zero.
The resulting alarm is a programmed Boolean decision. The exact halt
test above uses the mask compiler's choice of phase instead.

## Verification

Import [MaskCode](../../../Rule30/CompassQueueMaskCode.lean) in
`Rule30.Rotor.Front.Pair.Compass.Queue`. The main statements are
`Mask.exact`, `Mask.common`, `Mask.carried`, `Mask.emptied`,
`Mask.shared`, `Mask.singleCell`, `Degree.repeated`, `Degree.earlier`,
`Degree.schedule` and `Degree.live`. The progression result is
`Mask.line`, its use of the tap is `Mask.isolate` and termination
of the finite search is `Mask.works`.

~~~sh
make orbit_fast
python3 -m research compass_queue_mask 2 --replay --direct
python3 -m research compass_queue_mask 1 --growth 1 --replay
python3 -m unittest discover -s tests -p test_compass_queue_mask.py
~~~

The compact parser checks the actual Queue commands and their times.
The native period replay checks every retained strobe and header read
against independent Rule 30 evolution of the bare seed. The direct
two-bit run also checks 28,762 consecutive strobes through bare-seed
tick 117,805,057, with no period shortcut. Each installed word starts
at its own launch offset on that trajectory. Neither replay builds
the full long left rail. The return, first occurrence and infinite
silence are Lean theorems.
