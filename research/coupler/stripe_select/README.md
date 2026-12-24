# A changed record chooses the next write

One Rule 30 row can run **any finite chain** of this operation.

1. The incoming address b selects P when high and Q when low.
2. Toggle the selected bit. Keep the other bit.
3. Send the value just written as the address for the next pair.

Both records have two literal copies. The write changes both
copies of the selected record. An optional mode bit sends the
old selected value instead. Changing just one cell in the initial
row can exchange the next two destinations after an arbitrarily
long common prefix.

The literal layout restores the **entire unread suffix** at
each handoff. This includes all future operands, control bits,
spacings and an arbitrary extra word. Each block is used once.
There is one incoming address bit and a finite supply of fresh
pairs. Reusing a changed pair on a later visit and generating
further pairs during execution remain open.

[Two additional schedules](CODE.md) give a compact layout with
one write every 64 ticks or a longer layout that restores all
previous results simultaneously at every handoff. Both use a
precomputed encoding of future blocks.

[A second signal](TRAIL.md) carries the first record after the
preceding write. Even when the next address is a constant and the
next seven outputs agree, the following tick can recover the
original decision in a single site. A [four-tick return](RETURN.md)
makes that decision control a subsequent write after two constant
commands. Such returns can be repeated and mixed with ordinary
writes.

[A programmable receiver](GATES.md) can compute any two-input
Boolean function of the incoming address and first record.
The answer chooses which of the next two operands to change.

[A stored bit](LATCH.md) now survives any finite number of
address changes and repeated reads. The same value can steer
another write. Each operation uses one prepared receiver.
[A two-bit program](FILTER.md) can now pass both live results
to a comparison with a growing register. One command uses every
lower bit and both program inputs. When a changed input survives
the comparison it can drive arbitrarily many simultaneous writes.

[A six-tick receiver](REARM.md) can follow a compact finite
program and keep operating indefinitely. Each cycle regenerates
the same initial operands. In hold mode a local word reports a
high final result exactly.

[A growing register](BANK.md) supplies changing operands after
the program finishes. The same two cells repeatedly choose a
write, then set, clear or preserve a third cell. This occurs at
every higher rank. The timed choices at one rank identify the
entire input word. The later instruction order remains constrained.

[Two transfers with live operands](BANK_RELAY.md) now follow
one another on the same growing register. The middle pair's
first return triggers the second operation. The first result
also affects how long the next operation takes. [The same rule](BANK_CASCADE.md)
for taking first returns now applies at every rank. The later
transfers can invert a signal in flight. Several launches can also
share an emission, so the resulting stream needs further analysis.
[Loading a word of first returns](BANK_DISPATCH.md) lets the first
launch carry any chosen lower bits followed by the answer of a
finite program. The initialized word subsequently follows a fixed
triangular update on every launch.

[One input changes every higher rank](BANK_RESPONSE.md) in this
layout. For any unprepared higher rank there is a time when the two
inputs give opposite first-emission updates. The chosen update
acts on its own result again when the lower field returns. Finding
that return currently requires comparing the full lower field.

[Four cells](BANK_LATCH.md) describe a different sequence of
operations at each settled rank. They identify every idle, hold or
toggle and encode the previous emitted value. The next operation
uses that value, even after an arbitrary idle interval. Every lower
value can affect a higher toggle. The schedule of operations still
comes from the register dynamics.

[A 32-cell controller](BANK_VOTE.md) now reuses both the enable
and the operand computed in the previous round. One setting of
a third bit cycles through all four states every 8,192 ticks.
[A spatial test](BANK_VOTE_CLOCK.md) recognizes every round
on all eight inputs from a single row. A [29-cell pattern](BANK_VOTE_DEPTH.md)
now marks launches of variable-depth memory scans on the high
seed. The last output controls a write at the address just read.
[A chain of CNOT gates](BANK_VOTE_FLOW.md) starts from every
such answer. The new target becomes the next source. A single
neighbor decides whether the transfer can happen immediately.
[One finite patch](BANK_VOTE_FLOW_MERGE.md) can bring any finite
group of visits together onto one common path forever. A first
timing word precedes the meeting and another follows it.
[Every adjacent pair](BANK_VOTE_TRIPLE.md) computes a Toffoli
output from its three current inputs. On a recurring short scan
both control cells return unchanged. [The selector](BANK_VOTE_FORK.md)
then distinguishes a read at depth nine from one arbitrarily far
away. The same initial cell selects the branch on every visit.
On [one other layout](BANK_VOTE_PIVOT.md), the written bit
alternates. It selects depth 15 and records of unbounded depth
in turn. At the next update the same register still holds the
previously written value. At selected far reads, [the last two
outputs](BANK_VOTE_RISE.md) now jointly choose a still deeper write.
The selected addresses never retreat and have no upper bound.
[Local contacts](BANK_VOTE_TRACK.md) identify these visits without
a list of dates. A [passive shuttle](BANK_VOTE_BOUNCE.md)
now needs only one active flag on the original seed and at most two
on the allowed edits. Its heads can separate without bound.
[An exact limit](BANK_VOTE_OFFSET.md) now shows that every added
western high eventually fixes the address on the doubling schedule.
Even using all far clocks, two inputs with unbounded reads have
the same finite space-time patterns. A [record tie](BANK_VOTE_STOP.md)
now signals bounded depth exactly. The passive token checks two
raw cells and a flag. It stays silent on all unbounded runs.
[One probe at a time](BANK_VOTE_PAIR.md) also suffices. Compare
two scans and retain the clock class of the deeper one.
[One extra high](BANK_VOTE_LIMIT.md) can give an arbitrarily
late first alarm. All reports then form one arithmetic progression.
At [arbitrarily deep data slots](BANK_VOTE_PAYLOAD.md) a physical
write can become the next marker, flip a fresh target and send
the record alarm. Its value still encodes one initial bit.
[A finite command list](BANK_VOTE_SCRIPT.md) can choose the order
of two physical writes per instruction. A single edit ends the
list with a tie. The order and ending are programmed in advance.
[Two neighboring pins](BANK_VOTE_RELAY.md) control recurring NAND
and OR writes at arbitrary depth. A specified marker reports
exactly when the inputs differ.
[A fixed comparison schedule](BANK_VOTE_SEEK.md) recognizes
the 10 case without a supplied location, even with extra data
beyond a guard.
[Every finite eastern input](BANK_VOTE_EAST.md)
retains an advancing trajectory. The input returns intact at
each selected launch. On [one input](BANK_VOTE_EAST_BIT.md) the
CNOT result chooses the next address and supplies the next CNOT.
One branch reaches unbounded depths. The control alternates.
[A transfer chain on every eastern input](BANK_VOTE_EAST_BRIDGE.md)
selects the next scan with two previous answers and passes its
result into the next chain. The selection interval can grow.
[Eight alternate decisions](BANK_VOTE_EAST_ROUTE.md) now keep every
previous selected address, date and consumed result intact.
[The first n transfers](BANK_VOTE_EAST_STRIP.md) have a common
finite time bound on every sufficiently deep scan.
[Arbitrarily many earlier answers](BANK_VOTE_EAST_INDEX.md)
select the next address at a common launch. The address still
encodes the first initial mismatch.
[A growing block of answers](BANK_VOTE_EAST_RELAY.md) now crosses
each launch. Two of them influence the next two delays.
[The same variable word](BANK_VOTE_EAST_CADENCE.md) can survive
arbitrarily many readings, control timing on each, and then
select another marker.
[One orbit generates every word](BANK_VOTE_EAST_RULER.md) and
acts on the first mismatch. [Each intervening scan](BANK_VOTE_EAST_RULER_BLOCK.md)
can read the same word in a different code. [All remaining digits](BANK_VOTE_EAST_RULER_SUFFIX.md)
control transfers after selection and determine the next deeper marker.
A counter still fixes the order of ranks. [Any finite timing program](BANK_VOTE_EAST_RULER_PROGRAM.md)
can precede each variable word on the same chain.

[An incoming three-bit record](MAILBOX.md) can arrive after an
arbitrary number of rounds of a seven-cell gate. At the first
occupied slot, a new input combines with the result. The answer
reaches two further writes. Thirteen receivers can copy the old
value on the same tick as the first write.

[One incoming bit](MAILBOX_SEND.md) can now carry that answer
into a growing bank. Every higher rank reuses a nonlinear choice
at a time common to all four gate inputs.

## A single transfer

Use R(t,j) for physical site j+t at tick t. At the start of one
transfer take local coordinates with the receiving block at
j = 0. For any positive multiple D of 64, place these cells in
increasing order. The two sides beyond them may be arbitrary.

| Positions | Initial values |
|---|---|
| 0, 1 | Q XOR F, 1 |
| 2, 3 | P, P |
| 4 | 0 |
| 5, 6 | Q, Q |
| 7 through 10 | 0, 1, 1, 1 |
| 11 through 2D−1 | all zero |
| 2D, 2D+1 | b, 1 |

P and Q are independent. With F = 1 the next address is the
selected new value. With F = 0 the next address is the selected
old value. The cell at 0 is one copy of Q or its complement,
written without knowing b.

The **first high at R(t,11)** occurs exactly five ticks before
the result. At that tick R(t,10) reads NOT b. The receiving
block can use this local marker without a counter. At D the
raw sites 0 through 6 in the moving frame are

```text
address   1   P′   P′   0   Q′   Q′
```

| b | P′ | Q′ | Address when F = 1 | Address when F = 0 |
|---:|---|---|---|---|
| 0 | P | NOT Q | Q′ | Q |
| 1 | NOT P | Q | P′ | P |

The two outgoing sites have exactly the required incoming
format. The next transfer uses that same cell as its physical
control. The circuit needs no readout or intervention to run.

## A chain with literal future data

Start on blanks. Place an arbitrary spare word at the west.
Working backwards through the desired pairs, if the tape so far
has length w, append the eleven-cell block and enough zeros
to make this addition exactly 2D cells long. Use D = 2^(w+11).
Finally append the starting address and a 1. No address trace
is evaluated during this preparation.

At every boundary the entire region strictly west of the block
just processed has its original contents. Thus even the next
receiver with an unrelated choice of P, Q and F is ready to
accept the actual result. The next address travels to this new
block one ordinary site west per tick between outputs. Spacings
become extremely large. A small number of stages already puts
literal replay beyond practical reach.

For example, changing F in any block changes only its cell 0
in the initial row. The next block still has identical raw data
and the same arrival time. In one run its P copies change. In
the other its Q copies change. The [comparison proof](../../../Rule30/CouplerStripeSelectExchange.lean)
uses the two unmodified initial rows throughout.

## Why the operation works

The receiver on a blank eastern side has period dividing 64.
During the last six ticks the two incoming possibilities have
reached one of four short patterns. This follows after only five
steps of free propagation through blanks, independently of the
eastern continuation. Lean checks the resulting 19-cell
calculation directly for all inputs. No cell strictly west of
the receiver can yet have seen the incoming address. Extending
a periodic eastern region an additional w sites to the west costs
at most a factor of 2^w in its period, which gives the literal
suffix bound.

The proof endpoints in `Rule30.WriteChain.Select` are
[Ready.contact and Ready.first](../../../Rule30/CouplerStripeSelectMeet.lean),
[pass](../../../Rule30/CouplerStripeSelectPath.lean),
[handoff and rewrite](../../../Rule30/CouplerStripeSelectHandoff.lean),
[single](../../../Rule30/CouplerStripeSelectMode.lean)
and [exchange](../../../Rule30/CouplerStripeSelectExchange.lean).
The rewrite theorem equates the two changes of the next block
directly to the selected, newly written cell and its complement.

## Short replay

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select
python3 -m unittest tests.python.coupler.test_coupler_stripe_select
lake build Rule30.CouplerStripeSelectExchange
```

The [replay](coupler_stripe_select.py) uses a denser variant.
It solves the passive tape backwards before choosing the first
address. Each upcoming block is loaded literally at its own
launch, while more distant blocks are still encoded. It checks
ordinary forward evolution on an unedited row. These short
runs do not use the large literal spacing bound.

| Output tick | Address | Old P Q | New P Q | Next address |
|---:|---:|---|---|---:|
| 64 | 1 | 10 | 00 | 0 |
| 128 | 0 | 00 | 01 | 1 |
| 192 | 1 | 11 | 01 | 0 |
| 256 | 0 | 01 | 00 | 0 |
| 320 | 0 | 10 | 11 | 1 |

The [tests](../../../tests/python/coupler/test_coupler_stripe_select.py)
also check literal restoration with three spare bits and a
nonzero eastern continuation, all sixteen single-block cases,
and all ordered pairs of the four data combinations for both
starting addresses and both common modes.
