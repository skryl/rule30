# Every sixth tick after a finite write program

A [compact write program](CODE.md) can enter a receiver that
operates forever on the same Rule 30 orbit. The input address
is a single cell at physical site 0. The program can have any
finite length. Its final output enters the receiver directly.
The receiver's marker is absent until this handoff.

* **Hold** keeps choosing the same record. A fixed 21-cell
  word at a west-moving station appears if and only if the
  finite program finishes high. It then repeats every six ticks.
* **Alternate** chooses the other record every six ticks.
  The changed bit at each write supplies the next address.

There is one live address bit. The receiver regenerates the
same two operands each time. This gives unboundedly many
operations with fixed operands. The program still needs one
prepared block per independently specified pair. Recovering
an arbitrary old record or supporting an unbounded queue of
independent data remains open.

## Coordinates and timing

Index the observed row at tick t by j, meaning physical site
j−t. At handoff, and six ticks apart thereafter, bit b at j=0
selects P for 1 and Q for 0. A 1 at j=1 completes the command.
P and Q initially occupy j=−10 and j=−6 and hold 1 and 0.
Their east-moving paths arrive at j=2 and j=6 after six ticks.

| b | P after | Q after | Next b in hold | Next b in alternate |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 | 1 |
| 1 | 0 | 0 | 1 | 0 |

The output at j=0 through 6 reads

```text
next   1   P′   P′   0   Q′   Q′
```

Only the selected path changes its bit. The entire half-line
j<0 has already returned to its starting state, independently
of the command or any cells farther east. Thus the receiver is
ready again, with a new pair of east-moving paths. Each choice
in alternate mode equals the selected result at the preceding
write. Two seeds that differ only at site zero keep opposite
phases whenever the finite program transmits that difference.

A list of n records takes 64n ticks. Append one identity
record (P,Q,F)=(0,1,1) of duration 64(9−n mod 9) ticks,
where the remainder is taken before subtraction. Call the
total T. It is a positive multiple of 576. For the chosen
mode a fixed raw word occurs at j=−20 through −1 exactly
at T+6k for every nonnegative k. The code below uses the
lowest bit for the westernmost site.

| Mode | Marker | Western period, indexed by physical site mod 36 at tick 0 |
|---|---|---|
| Hold | `0x7a5da` | `0x365716a7a` |
| Alternate | `0x7a482` | `0x8d95c5a9e` |

Extending the hold marker by a 1 gives the 21-cell report
`0x17a5da` at physical sites −20−t through −t. Examining it at
every tick needs no timer or length information. Exactness
concerns this moving station only. This report tests the
output of a finite program whose duration is fixed at launch.

## Why the result extends to all programs and all time

1. The compiler prepares a passive row before choosing b.
   In the east-moving frame the receiver's required 128 cells
   precede the desired final image of the passive tape.
   Rule 30 can be inverted there from east to west with a
   blank eastern tail. The finite program itself remains
   unchanged. At the meeting time the command cannot have
   affected the part strictly west of the receiver.
2. Every 14 consecutive cells of the western period force
   the same inverse pair for all four boundary conditions.
   One backwards step therefore costs at most 13 cells of
   agreement in the east-moving frame. The initial row is
   periodic for sites at most −129−15T and blank east of 1.
   The two western periods differ by a shift of two cells.
3. A 20-cell marker forces the next six eight-cell windows
   to its east within the marker, following the station.
   Their intermediate phases differ from both the marker's
   final eight cells and the zero interval at each new
   ordinary launch. Earlier during a transfer a required high
   bit lies in a blank gap. The identity record excludes
   a matching preimage exactly six ticks before handoff.
4. Lean checks the six-tick receiver including all 32 possible
   assignments of the five trailing cells in the output cone.
   Induction on the number of visits then gives the two
   infinite behaviors.

The Lean proofs live in `Rule30.WriteChain.Select.Rearm`.
See [cycle](../../../Rule30/CouplerStripeSelectRearmCycle.lean),
[Armed.again](../../../Rule30/CouplerStripeSelectRearmLoop.lean),
[recover](../../../Rule30/CouplerStripeSelectRearmRecover.lean),
[outside and independent](../../../Rule30/CouplerStripeSelectRearmSeed.lean),
[stage and schedule](../../../Rule30/CouplerStripeSelectRearmStation.lean)
and [report, ever, loop and oscillates](../../../Rule30/CouplerStripeSelectRearmResult.lean).

## Replay

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_rearm --address 0
python3 -m research.coupler.stripe_select.coupler_stripe_select_rearm --alternate --repeats 100
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_rearm
lake build Rule30.CouplerStripeSelectRearmResult
```

The separate forward replay samples every marker, the initial
records, all finite transfers and each receiver write. It also
checks the final 128-cell wall. The finite checks provide
examples of the Lean statements.
