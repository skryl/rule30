# One exact cyclic tag step and an output emptiness cell

For any nonempty cyclic tag configuration, a [table bank](TWIN_GATED_BUNDLE_CHAIN_TABLE.md)
produces the entire next tape and next phase as two physical registers
on a Rule 30 orbit. One fixed sample for the chosen tape length and
program reports whether this step empties the queue. The Lean theorem
also applies to the project's fixed universal eight-rule source.

**This is a single step.** The output registers do not yet supply
the next input in the required format. A continuing simulation and
a halt criterion for the full execution remain open.

## Encoding

Place a terminal one after the tape. Read the head as the least
significant bit. For this code C,

```text
C(empty)  = 1
C(b · w)  = 2 C(w) + b
C(w · u)  = C(w) + 2^length(w) (C(u) − 1)
```

The sentinel makes the representation injective, including trailing
zeros. For a program with m rules and current phase r, the integer
input is m C(b · w) + r. Divide it by 2m. The quotient is C(w).
The residue is r for a low head and m+r for a high head.

For tail length L, the table adds zero for each low-head residue and
adds 2^L (C(rule[r]) − 1) for each high-head residue. In both halves
it writes (r+1) mod m into the rear. The two physical counts now
represent exactly the next configuration, including appended zeros.

All phases and heads at a given L use the same table, bias and
observation schedule. The divider uses a unary input interval ending
at m 2^(L+2). The word widths also depend on the numerical values
of the appendants. This makes the full fixed-source construction
extremely large even on short inputs.

## Direct stopping sample

The first low on the output line occurs at C(next tape). Every
such code is at least one. The sample at index one is low exactly
when the output tape is empty, with no scan of the queue or search
through the spacetime.

For the eight-rule construction, let B be `Tag.baseAt` for the fixed
source and L. The sample is

```text
tick = 27,133 + 15 B
site = tick + 235,643
```

The full unary line has spacing 15 in both coordinates. Eight other
direct pins report the next phase. The early phase pins arise from
the inverse preparation of the patch. They cannot be effects of
the later unary read.

## What was checked

```sh
make preload_fast orbit_fast
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag 0
python3 -m research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag 1
python3 -m unittest -v tests.python.bobbin.test_bobbin_relay_rail_twin_gated_bundle_chain_tag
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagFixed
lake build Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagCompact
```

AVX-512 replay used a one-rule table with appendant `1` and a
one-symbol tape. The two patches were 249,804 cells wide. At tick
199,258 and site 199,666 the sample was low for input `0` and high
for input `1`. The measured output codes were one and three.
A separate two-rule replay with appendants `0` and `1` returned
codes two and three for a high head at the two phases. Those rows
each contained 546,611 patch cells.

The eight-rule test in Python checks the arithmetic via a short
illustrative payload. The actual universal table is covered by the
Lean theorem `Tag.fixed`. No native replay of its full unary layout
was attempted. `Tag.command` proves both register values with an
arbitrary unused continuation, `Tag.common` proves the common
periodic exterior and `Tag.halt` proves the emptiness equivalence.
The compact one-symbol loader has its own theorem `Tag.compact`.

## Required return

A next step needs to turn the updated front code and rear phase
back into a single dividend, admit it to the divider, handle the
changed tape length and furnish the next command bank. Preparing
another patch from the measured numbers would be an external
intervention. The one-step result does not perform this return.
