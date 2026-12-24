# An addressed write that rearms with data from a growing register

A finite [gate program](GATES.md) and an arbitrary n-bit word W
share one Rule 30 row. At the end of the program a computed bit b
arrives at a [register](../../bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBank.md).
The register combines b with a physical pulse from W. That result
chooses which of two memory cells changes. Their contents become
a new command that operates the next cell.

The pair keeps receiving commands. Both values of its second
operand recur, and every higher register generated on the same
orbit has its own pair. The timed writes at **any one** of these
pairs retain enough information to identify all of W and b.
Nothing reads, alters or steers the automaton to make this happen.

The remaining limitation is control over the order of the writes.
The finite program supplies one result. Later updates follow the
specific growing register dynamics. A higher register cannot write
back to an earlier west-moving ray.

## A first write depending on every input

At tick t, ray j is physical site j−t. Let j be the nth register
tap, numbering from zero. Put C, D and E at rays j+3, j+4 and
j+5. Let T be the handoff time.

| Tick | Directly observable sites |
|---|---|
| T | Lower taps contain W. Rays j−2, j−1, j, j+1 contain p, 0, b, 1. |
| T+1 | Ray j contains a = b XOR p. |
| T+2 | C,D contain 0,1. Ray j+2 carries NOT a. |
| T+3 | C,D,E contain a,a,1. |
| T+4 | E contains NOT a. |

For a = 1 only C changes. For a = 0 only D changes. In both
cases the selected new bit is a. D and E form the same two-cell
command format the program accepts. E uses the two copies on the
following tick.

The pulse p is the [odd-parity truth table](../stripe_bank/DEGREE.md)
on the n lower bits at a chosen clock phase. For each bit of W
there are two assignments differing only at that bit for which
the destinations exchange. The program result b and the operation
time stay the same. Different W can require different passive
preparations. For fixed W and program, changing the initial
command changes **one physical cell**.

## A receiver with a changing operand

Write Q(t) for ray j at tick t. From T onward, ray j−1 stays
low, ray j+1 stays high and ray j+2 at t+1 equals NOT Q(t).
The address Q(t) complements after P = 4 × 2ⁿ ticks. Here is
the resulting update for C,D from t+1 to t+2, with c,d their
old values.

```text
C′ = Q(t) AND NOT c
D′ = (NOT Q(t)) XOR (c OR d)
E at t+3 = C′ XOR (D′ OR E at t+2)
```

Whenever C is zero, exactly one of C and D changes. A high C
clears on the next tick. In every full period of 2P ticks after
settling, these three cases must occur.

| Q(t) | Old C,D | New C,D | Operation on E |
|---|---|---|---|
| 0 | 00 | 01 | Set |
| 0 | 01 | 00 | Hold |
| 1 | 01 | 11 | Clear |

The fourth case, Q(t) = 1 with old 00, would invert E. The proof
does not require it. The three guaranteed cases follow by pairing
the receiver with itself P ticks later. Their drive bits are
opposites. After a positive even number P of steps the two
states exchange. A checked finite graph excludes such a path
if it avoids any one of the three cases.

The same analysis holds at every generated rank m with its own
P = 4 × 2ᵐ. Successive taps are separated by at least ten cells.
A fixed tap is eventually periodic. There is no single bound on
the periods throughout the growing set of taps.

## Reading just the 01 events

A 01 pair has a special role. The very next tick both C and D
equal Q(t) and E is high. At the loaded tap the first designated
01 occurs at T+2. For each subsequent tick let R indicate whether
C,D read 01. The physical update gives

```text
R(t+3) = (NOT R(t+2)) AND (NOT ray(j−2,t)).
```

Thus the lower register stream decides when the receiver rearms.
With W fixed, opposite results b yield exactly the same future
01 times from T+2 onward. The two executions make opposite
choices on every such event. No prescribed spacing is necessary.
Starting two ticks after the source becomes active, every P+1
consecutive observations include 01. A longer gap would force the drive bit to
alternate at each tick, in conflict with its even half-period.

A measurement can retain only the timed 01 events and D one tick
after each event. From any such event onward a one-bit decoder
with one tick of lookahead reconstructs the address stream.
At time index t, the event means C,D = 01 at t+1.

* If an event occurs, the subsequent D gives Q(t).
* If there is no event and the next index has one, keep Q(t−1).
* With neither event, complement Q(t−1).

In any aligned window of 2P+2 indices this gives P consecutive
address values. The complementary return determines all later
ones. The adjacent guard is zero, so the local inverse recovers
earlier rays. Two equal timed windows at the same rank and
elapsed time therefore imply the same physical tap address,
the same lower input W and the same program result. At the
loaded rank the window can start at T. At a higher rank it
must begin after both drives have settled. This identification
requires the chosen rank, its moving position and the relative
measurement date. It is an external readout theorem.

## Construction and checks

An identity footer with operands 1,0 in old-value mode makes
the program duration a multiple of seven. An additional delay
of 0, 7, 14 or 21 ticks selects the required pulse phase by
moving the initial command two sites east for each tick of delay.
The earlier two-site history at the terminal is identical for
both starting addresses. It can therefore drive the ordinary
bank compiler without knowing the answer. The resulting patch
uses the same period-28 western exterior and blank east at every
width.

The [forward replay](coupler_stripe_select_bank.py) supports
zero, one or two lower bits. With one lower bit the example
arrives at tick 392. For W = 0 the 01 dates start 394, 396,
398, 404. For W = 1 they start 394, 400, 402, 408. Both
initial address choices give these same dates. With two lower
bits A,B the example reaches ray 214124 at tick 399. The
first choice is b XOR (A AND NOT B). These dates are finite
examples.

```sh
make orbit_fast
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank --low 0
python3 -m research.coupler.stripe_select.coupler_stripe_select_bank --low 10
python3 -m unittest tests.python.coupler.test_coupler_stripe_select_bank
lake build Rule30.CouplerStripeSelectBankRead
```

The Lean proofs use `Rule30.WriteChain.Select.Bank`.

* [Timing and input independence](../../../Rule30/CouplerStripeSelectBankChannel.lean),
  [program and load](../../../Rule30/CouplerStripeSelectBankReceiver.lean),
  [reset and first branch](../../../Rule30/CouplerStripeSelectBankReset.lean)
* [Recurring writes](../../../Rule30/CouplerStripeSelectBankCycle.lean),
  [01 marker](../../../Rule30/CouplerStripeSelectBankMarker.lean),
  [common dates with opposite choices](../../../Rule30/CouplerStripeSelectBankTogether.lean)
* [Input sensitivity and growing family](../../../Rule30/CouplerStripeSelectBankResult.lean),
  [event decoder](../../../Rule30/CouplerStripeSelectBankEvent.lean)
  and [finite-window identification](../../../Rule30/CouplerStripeSelectBankRead.lean)
