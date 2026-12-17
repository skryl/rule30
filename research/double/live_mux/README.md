# A physical multiplexer for each two-counter instruction bit

[Mux.report](../../../Rule30/DoubleLiveRouteMux.lean) covers any four finite
instruction tables selected by simultaneous X and Y positivity
tests, for any two natural inputs and any finite horizon H. It
reads **one Rule 30 cell per selected bit**, at site 3 on ticks
96n+95. This includes both tests, the current label, the six
successor words and a single halt bit. No combination of output
lanes is needed to recover a bit.

There are 5+7·bitlength(M) slots per packet for M labels. This
reduces the [three-pin layout](../live_triple/README.md) from 256 to
96 ticks per logical slot. The [reflected clock](../live_mirror/README.md)
still uses a growing interval timer. H sets the number of layers in
the finite installation. It is absent from the observer, which
receives the label count and the one-site trace. Only selected
visits qualify a halt. Other packets can also show a halt bit.

## Four independently writable pins

Each slot has two tests A,B and two data inputs P,Q. The prescribed
levels at site 0 are high except for these four assignments.

| Slot phase | Site 0 |
|---:|---|
| 81 | NOT B |
| 85 | A |
| 89 | NOT P |
| 91 | NOT Q |

[Mux.Fits.select](../../../Rule30/DoubleLiveRouteMuxCore.lean) proves that
site 4 at phase 90 equals NOT(A AND B), and **site 3 at phase 95
equals P when both tests pass and Q otherwise**. All right exteriors
are allowed. The left inverse installs these raw pins, with the
same alternating and blank tails for every finite job. At each
possible low phase the first site to the right has reset to zero.
That fact lets the encoder solve to the left without consulting
any previous test answers.

[Mux.toggle](../../../Rule30/DoubleLiveRouteMuxWrite.lean) shows that flipping
site 1 at phases 82, 86, 90 or 92 changes exactly input B, A, P or Q
respectively. At that tick the whole physical row becomes equal to
the row of the alternative input. Every later tick agrees as well.

## Compiling the output bits

Take each bit of the instruction header and successor words under
all four hypothetical pairs of positivity tests. This is a Boolean
truth table determined by the program alone.
[Mux.synth](../../../Rule30/DoubleLiveRouteMuxWire.lean) turns it into four
wires. Each is a constant, one operand threshold, or its complement.
**No pin combines the two actual operands.**

* A single exceptional pair uses both threshold literals as tests.
  The data pins carry the exceptional and normal values.
* A bit depending on one threshold needs that test and a constant.
* For parity and its complement, the first threshold selects
  between opposite polarities of the second threshold.

All sixteen truth tables are covered. The switch between scaled
layouts is proved via [expand_eq](../../../Rule30/DoubleLiveRouteMuxLayout.lean),
which places each physical output in the corresponding sparse lane.
[Mux.direct and Mux.physical](../../../Rule30/DoubleLiveRouteMux.lean) identify
the literal unexpanded site-3 value of every selected bit.
`bounded` gives sampled halting through H. `family` ranges over
separate finite installations.

## A control edit and a silent edit

The [steering theorem](../../../Rule30/DoubleLiveRouteMuxSwitch.lean) uses
the same three-label example as Triple. Both counters start at 1.
On the first DEC X, the high bit of the successor is a multiplexer
with A = B = P = 1 and Q = 0. The result at tick 1247 is one.
One flip of site 1 at tick 1234, 1238 or 1242 makes it zero.
Flipping the unused input at tick 1244 leaves **every** site-3
phase-95 sample unchanged.

| Intervention | First return | Second return | Registers | Selected halt through H = 2 |
|---|---:|---:|---|---|
| None or unused Q | 875520 | 1579584 | (0,0) | yes |
| Any of A, B, P | 882816 | 1641600 | (1,1) | no |

Only one sampled gate output changes in the active cases. The
clock then selects a different path through the available packets.
These edits do not alter the distant packet data.

```sh
lake build Rule30.DoubleLiveRouteMuxSwitch
python3 -m unittest discover -s tests -p test_double_live_mux.py
python3 -m research double_live_mux 0 1
python3 -c 'from research.double.live_mux.double_live_mux import switch; print(switch(), switch("x"))'
```

The tests cover all sixteen Boolean programs, all 64 single-pin
interventions on the local gate, the complete physical orbit through
a two-visit example, and an XOR halt. The larger `switch` example
samples the physical cone through tick 1247 and checks the verified
unchanged suffix arithmetically. Lean covers the full traces.
