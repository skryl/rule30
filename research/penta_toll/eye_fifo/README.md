# The eastern return only needs to preserve order

[Eye](../eye/README.md) already reads a raw eastern bit and emits
a raw western bit repeatedly on ordinary Rule 30. The fixed
interpreter still needs an initial eastern input that makes those
streams carry the computation. The affine delay law can now be
relaxed to **one direction of prefix matching**.

[Eye.universalOrder](../../../Rule30/PentaTollEyeFIFO.lean) proves that the
same stationary plate fires exactly on termination under this condition.
Equivalently the sparse single-site pattern occurs arbitrarily late.
The rule, western installation, initial packet and detectors are
unchanged. There are no delivery deadlines, queue sizes or generation
markers in the condition.

## Two lists of labels

Keep P = 69,537, R = 496,116 and D = 20R. Label the natural numbers
by the fixed [periodic table](../../../Rule30/PentaPitchIndex.lean). Read the
entry indexed by floor((i mod R)/5), using the fixed dummy if out of
range. Every token thus has at least five consecutive positions per
period. An input program and its state determine the finite initial
word W by the [Triad encoder](../../../Rule30/PentaTriadSource.lean).

On one ordinary orbit X make two lists in increasing time order,
retaining only the labels of high bits.

* The western list B(k) uses turn numbers i below k, labeling
  X(Pi + 8, −1) with the label of i.
* The eastern list A(j) uses positive slot numbers i below j, labeling
  X(PDi − 344, 220) with the label of i.

The sufficient condition [Eye.FIFO](../../../Rule30/PentaTollEyeFIFO.lean) is

    For every k there exists j with A(j) = W ++ B(k).

The integer j may depend on k in any way. The condition contains no
test of any simulated state or of the alarm. Even the reverse prefix
inclusion and the chronological order of related events follow
from the proof. [Return.fifo](../../../Rule30/PentaTollEyeShift.lean)
shows that exact affine delivery implies this condition.

## How matching yields causality

The [lamp calculation](../../../Rule30/PentaTollEyeDispatch.lean) proves that
each physical slot spells exactly the output labels of its incoming
token. A low input emits nothing and leaves the phase unchanged.
[Eye.sweep](../../../Rule30/PentaTollEyeSweep.lean) extends this to any
finite interval of slots and includes its raw reporting behavior.

Take the first cut after W has arrived. If the previous generation
ended at slot boundary a and the current one at b, the new emissions
are the suffix B(Db) minus B(Da). They form the next generation
of Triad. Match W ++ B(Db) to obtain a new cut. This cut must be
strictly later than b. Every [generation is nonempty](../../../Rule30/PentaTollEyeBusy.lean),
since a counter instruction takes one or four passes to reach another
nonempty word, and a halted machine reproduces its word.

The resulting [intervals](../../../Rule30/PentaTollEyeRound.lean) cover all
slots. All reporting events agree with Triad and all actual arrivals
are accounted for. In particular [Ordered.available](../../../Rule30/PentaTollEyePending.lean)
proves that A(i+1) is a prefix of W ++ B(Di) at every i. The western
emission paired with any generated input was already made before
its receiving slot began. At each generation boundary the entire
pending suffix is exactly the next Triad word.

## A necessary test on one nonhalting input

Use the same fixed interpreter for the three-instruction CM2 table
`incX, incY, decY 0`, starting at address 0 with both counters zero.
Every three instructions X increases by one and Y returns to zero.
[Eye.pressure](../../../Rule30/PentaTollEyePressure.lean) proves that **any**
solution of the order condition for this one input must have all of
the following properties.

* The stationary plate stays silent forever.
* The number of outstanding labels exceeds every bound arbitrarily
  late. For every delay d there are arbitrarily late slots j where
  even A(j+d) has fewer labels than W ++ B(Dj).
* The complete temporal traces at sites −1, 4 and 220 are each
  nonperiodic after every transient. Every pair of adjacent sites
  from −1 eastward contains at least one such site.

The proof follows the [actual fixed interpreter](../../../Rule30/PentaTollEyeCounter.lean)
through every source instruction. Its first counter reaches
arbitrarily large values. At those instruction boundaries the
[full outstanding word](../../../Rule30/PentaTollEyeLoad.lean) is the encoded
pair of counters. The two mirrored wings grow with the counters,
while the central marker for X occurs exactly once per such word.

Both streams therefore contain arbitrarily late intervals of
unbounded length with just one labeled X marker. If a raw stream
had period p there, its marked highs would have period pR, so
length at least 2pR would contradict uniqueness.
[Variation](../../../Rule30/PentaTollEyeVariation.lean) gives a finite
mismatch for every proposed short period in these same intervals.
Finally, two adjacent periodic columns would propagate periodicity
all the way west by the left-permutive Rule 30 equation.

These are necessary conditions for this return design. An initially
periodic right background can develop a nonperiodic trace at any
fixed site. The test leaves such preparations open.

## Testing flexible service times

```sh
lake build Rule30.PentaTollEyePressure
python3 -B -m research penta_toll_eye_fifo --x 1
python3 -B -m unittest discover -s tests -p test_penta_toll_eye_fifo.py -v
```

The [replay](penta_toll_eye_fifo.py) supplies the missing queue
**externally**. It uses the small transfer program, the eight-tick
Rule 30 lamp, and symbolic state transitions between active slots.
It enqueues lamp dates, scheduling each next high at one of the five
matching residues after a chosen wait. It never consults the simulated
counter state to choose a delivery. With 125 visits and X = 1, Y = 0
both schedules have the first report on zero-based visit 78 and 47
reports total. The first-fit run reaches slot 78,357 and the irregular
one reaches slot 1,560,623. Tests also use exponentially increasing
waits, compare each nonempty slot against Triad, and check all pending
counts.

The remaining problem is to realize this order condition on the
unassisted orbit by an effective choice of finite eastern input with
a common periodic background. The variable schedules in the replay
are examples of admissible queue behavior, without any claim that
a given schedule is achievable by ordinary Rule 30.
