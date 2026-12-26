# A literal selector, an addressed bank and two pins at a Ruler rank

One initial bit controls a later physical write at an arbitrarily
distant record. Separately, on the growing Ruler hierarchy fed by
the bank, two adjacent initial bits at any chosen reference rank
change a transfer and its successor. The first construction has
linear input width. The second can require a very long gap of
blank sites. Both work on one ordinary Rule 30 orbit with fixed
zero backgrounds.

## What one pin does

[Bit.single and Bit.input](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnBitEdit.lean)
prove that each 48-site instruction has a single freely edited
literal z. Its opcode and every other site in the entire row are
unchanged by editing z. The instructions take a running bit a
to one of

    a OR z       (NOT a) OR z       z XOR a       z XOR (NOT a)

At the display time, moving sites j+1,j,j−1,j−2 contain 0,v,z,0.
Here v is a or its complement as specified by the opcode.
One tick later j−1 is the XOR, and j−2 is the OR. The opcode
selects a raw site to supply the next address. Arbitrarily many
instructions compose. The address starts at c XOR (NOT op)
from the two pins of a 17-site board.

[Bit.coupled, Bit.control and Bit.protect](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnBitControl.lean)
relate that earlier site to a later addressed write. Put any number
of records that retain the address between the last instruction and
the target. Flipping the final XOR instruction's z reverses the
target data at either a low or a high tag. A keep tag preserves its
original data under either choice. This comparison holds at fixed
input-independent times, with the later memory image identical
in the two experiments. It proves physical dependence on one
initial pin and consistency with the earlier raw output. It does
not establish that changing only the intermediate output by hand
would change the later address.

## The 66-site records

Count sites in the frame moving east at unit speed. With no 48-site
instructions, the setup uses 27+66n bits, including a 10-site header.
[Return.run](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnRun.lean)
checks the controller at ticks 38 and 39, then gives an ordered
sequence of visits. On record i, set j = −27−66i. Initially the
three positions j,j−1,j−2 are the local data d,z,u. The remaining
encoding in the 30-site tile and 36-site connector can depend on
the tag, route and local data. Neither component receives the
incoming address. At a visit

    v = d XOR mask(tag,address)
    mask(keep,a) = 0
    mask(low,a)  = NOT a
    mask(high,a) = a

    j+1,j,j−1,j−2     hold    0,v,z,u
    j−1,j−2 next tick hold    z XOR v, u XOR (z OR v)

The second operation is a CNOT when v is zero and complements
u when v is one. The next address is retained or taken from v
or either of the two new raw bits. This is a one-bit serial
control state. The spatial array can grow without a fixed bound
on the number of records. A full return restores the input.

[Return.earlyRead](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnFast.lean)
proves a staggered schedule 2^(28+44i)·(m+1)−6 for all m ≥ 0.
The width to the west of the measured sites plays no role in
their dates. The more general mixed instruction and record proof
uses 2^(37+48p+66i)·(m+1)−6 after p literal instructions and i
records. These are exponential bounds.

The proof reads the last six ticks before a guaranteed return.
In the moving frame the next cell is the current bit XOR the OR
of its eastern neighbors. Knowing a returned row determines the
preceding row from east to west. Six applications give a small
finite-state scan. The two traces at the output of the header
serve as the address alphabet. The local proofs verify the scan
and the live Rule 30 updates. No reverse operation is performed
by the machine.

[Cycle.triple and Cycle.blocks](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnPeriod.lean)
give an improvement independent of the bank. An even return
period P of a moving suffix extends three sites west in 4P.
The first two new sites repeat after 2P and 4P. Compare the
third site's values 2P ticks apart by XOR. The change in this
difference over a further P ticks alternates or stays constant.
Evenness of P suffices to recover the third site at 4P.

## Two independently loaded pins at any reference rank

[Return.together](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnRanks.lean)
adds the 32-site Ruler fixture to the 66-site array, for 59+66n
sites in total. Every aligned epoch T has the entire array on
display at T−6. At T−5 each record's branch bit and sum bit
are the data and first guard of a physical transfer chain. Every
one of these chains crosses all the reference markers. Adding
2^k epochs reverses the value at rank k and the following decision,
with every earlier value unchanged. All chains share the epoch
counter. This fact alone gives no independent write.

[Return.patch and Return.toggles](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnPatch.lean)
change just the initially blank site o of reference marker k.
At every epoch and on every lane, the value at that marker and
the decision for the next transfer reverse. Every earlier value
and lower-rank decision is preserved. The dates through the first
handoff from that marker are identical. The changed rank keeps
its toggling law.

[Return.adjacent](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnTwin.lean)
loads site o−1 independently. Under either choice at o, editing
o−1 reverses the live operand at the marker and the raw CNOT
result. It leaves the marker's data, the next waiting time and
the first two handoff dates unchanged. The decision one step
farther west reverses. This distinguishes a literal edit from
merely waiting for another counter value.

The reference markers are those of the **unmodified seed**.
After the sparse edits the chain remains unbounded and the
original lower readings survive. Preservation of all deeper
reference ranks is open. The address o may be very far away.
[Return.packed](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnPack.lean)
gives the exact Succinct.Seed for both edits using two literals,
a run of −1−o zeroes and the original nonnegative patch. Its
coordinate is supplied. No efficient rank-to-coordinate algorithm
or polynomial explicit initializer follows.

For rightmost high j and D = −1−o, the expanded width is
j+D+3. [Return.restore and Return.cost](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnCost.lean)
verify decoding and count the entire binary word, including the
negative origin. The length is j+33+2·log₂(j+1)+4·log₂(D) bits
with integer logarithms. It stores D twice, once to specify the
origin and once inside the repeated block.

For the common reference clock 2^(j+14), a rank-k marker is high
in the moving frame at tick 2^(j+14+k). Its backward light cone
must reach the original nonnegative patch. Thus D < 2^(j+15+k).
[Return.range and Return.linear](../../../Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveReturnBound.lean)
give a **7j+95+4k bit upper bound** including the origin.
The succinct input size is linear in the board width and rank
even though deriving the address could still be expensive.

## Replay and limits

From the repository root with orbit_fast built, run

    python -m research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive_return --backend avx512

The same checks pass with avx2. All 96 first-slot choices were
replayed directly through tick 2^22. Among the tested powers
2^8 through 2^22, only the last gave a common successful display
six ticks earlier. This smaller bound is experimental. Four
96-record arrays and 128 one-pin cases use native six-tick
windows only, starting from the unique computed predecessors
of the returned suffixes. Lean supplies the long-time return
proof. These replays do not simulate the full exponential horizon
of the large arrays.

A useful next test would route the growing rank's changed result
into a later addressed instruction while preserving the full
deeper hierarchy. Current returns restore the literal bank.
These constructions give neither a universal simulation nor
an intrinsic halt signal or a new explicit complexity lower bound.
