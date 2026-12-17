# A stationary Bobbin comparison during a generated write

The [Bobbin depth language](../../forward_loom_bobbin/depth/README.md) has
independently chosen inputs i and j. The cyclic tag queue empties
iff i=j. Here one Rule 30 orbit carries the complete moving queue
and a delayed [Loom comparison](../../../Rule30/CopperLoomDecision.lean).
One stationary site reports every positive input strictly **after
actual exhaustion**. It stays quiet forever on every negative input.

## What the trajectory does

Use the [five-X spacer](../../../Rule30/CopperLoomStream.lean) between the
two substituted operands. It vanishes from the FIFO after two
sweeps. The raw input u is the X/Y choice string, including the four
final X records. Let N be its length. There are W=5N+1 literal
tape bits, including the single trailing zero.

1. Sites beginning at the moving origin hold the 21 program bits
   followed by the W input bits. The [Seal clock](../seal/README.md)
   parses the original tape, every subsequent valid command and its
   unique wait.
2. The [first pass](../../../Rule30/QueueDialDepthSource.lean) renews all
   N records. XY becomes YX at the front. The generated high in Y
   writes a zero. At command k=W+6 the generated high in X begins
   a five-bit X append. Both branches have already performed at
   least N+1 actual [writes](../../../Rule30/QueueDialDepthWrites.lean).
3. A field appears at a width-dependent date S strictly inside that
   write. At S+10 one cell computes AND. On equal inputs the
   comparison pulse travels west. On unequal inputs a permanent
   shield prevents a false report from any later eastern activity.
4. The receiver monitors **two consecutive zeros at site 2** from
   initialization. The [source bound](../../../Rule30/QueueDialDepthCost.lean)
   puts a genuine empty-tape parse strictly before every first hit.
   No address, selected date or probe motion enters this detector.

## Dates and placement

The [installer](../../../Rule30/QueueDialDepthLayout.lean) uses total width
for the delay, receiver distance, clock stride P and eastern cut.
It measures the two operand sizes L and R separately by scanning the
six-record groups up to the spacer. The physical mask positions use

    S = 143 P 2^(2W−3)
    B = 1 + S + P 2^(10W+3)
    a = B + floor(L/10)       b = B + floor(R/10)
    base(m) = 9 + 286m
    d = base(B + floor((N−9)/60)) + 43

The two mask pairs are disjoint. Both are always present. A change
of depth increases either operand length by at least 120, so the
compressed positions still separate unequal depths. The encoder
needs no equality test, source trajectory, last-command calculation
or rank search. The entire patch can be made backwards from these
four toggles, the physical program and the literal tape.

At command k, k plus the remaining tape length equals 2W. After
the append, this sum is 2W+5. Bounds on Binary age give a common
[open interval](../../../Rule30/QueueDialDepthTiming.lean) containing both
S and S+10. The first positive detector time is S+50+572a.
The receiver distance is deliberately large enough to cover a
source-time upper bound on the equality family.

## What the comparison establishes

At S+10, the [decision](../../../Rule30/QueueDialDepthGate.lean) is at
base(min(a,b))+10. In a separate diagnostic, flipping that one
physical cell reverses the stationary result on **both** branches.
The same change destroys every tape parse at the original address
on every subsequent authenticated command date. This includes the
very next command and, on positive inputs, the genuine exhaustion
date. [Result](../../../Rule30/QueueDialDepthResult.lean) proves these claims
and shows that no fixed finite-state reader of the raw X/Y stream
decides the stationary outcome on the promised family.

The decision uses a parallel comparison of input lengths encoded
in the two mask positions. Its physical bit participates in the
moving parser's low digits. This is weaker than a causal derivation
from the regenerated head. The test is scheduled by width, and the
two-operand family is restricted. General local halt detection
and universality remain open.

## Verification

    lake build Rule30.QueueDialDepthResult
    python3 -m research queue_dial_depth
    python3 -m unittest discover -s tests -p test_queue_dial_depth.py

The Python check recomputes the exact source dates and command
counts. A separate finite Rule 30 replay shortens the delay to 143
and the station offset to 19. It checks the entire installed field,
the decision bit, ordinary and edited receiver traces. AVX-512
gave natural first hits 11061 and 17925 on (0,0) and (1,1).
Both unequal orders had no natural hit in the checked windows and
first hit 11061 after the edit. The shortened replay does not
implement the enormous full clock schedule. That chronology and
all-time silence are Lean results.
