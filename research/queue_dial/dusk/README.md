# One spatial trigger after arbitrarily many genuine Penta writes

[Dusk](../../../Rule30/QueueDialDuskResult.lean) strengthens the shared
generated head in [Mirror](../mirror/README.md). Choose any positive
integer r. On the fixed five-appendant Penta source, two inputs
have consumed all **30r original bits**. Their queues contain **9r
generated bits** each. The observer's current date, gauges, cyclic
rule, two slot phases and full search schedule coincide exactly.
The first generated heads differ.

At that comparison a fixed spatial test suffices. XOR the sampled
cell with the cell **12 sites farther east**. On both runs this
test is low at the first reading of every rejected candidate in
that search and high at the first reading of the selected candidate.
The actual sampled bits on the two runs are opposite.

The [trigger theorem](../../../Rule30/QueueDialDuskContact.lean) is about
these scheduled readings only. Other ordinary ticks remain unfiltered.
The family uses raw Penta inputs. It is not a family of compiled
two-counter halt reports. There is no autonomous release or
universality claim.

## Physical installation

The fixed western word is `000000111111`. In the moving frame it
returns complemented after 34 ticks and repeats after 68.
[West](../../../Rule30/QueueDialDuskWest.lean) checks every phase by the
local rule. There is always a changed cell after a dyadic interval,
since no power of two is divisible by 17.

Use the second input bit as a mask, defaulting to zero. For a high
mask, toggle input slots 1, 3, 6 and 8 modulo ten. This reversible
header transformation yields a label. Install the label followed
by `01` between the periodic west and zeros to the east. For a
high mask use its moving-frame image after exactly 34 ordinary
steps. [Seed](../../../Rule30/QueueDialDuskSeed.lean) writes the result as
a finite patch with the same two tails. A common displacement
depends on lengths and the maximum appendant size.

In the paired family, repeat either `0001001000` or `0100000010`
3r times. Their labels agree, so the two physical installations
are themselves moving-frame time slices of a single orbit.
Their rightmost changes after every dyadic interval coincide.
The raw western phases are opposite.

## Why the contact is shared

Number slots consecutively from zero, including newly written
slots. XOR each data bit with the mask except in slot 2 modulo 3.
The fixed path, width updates and phase transport follow Mirror.
[Search](../../../Rule30/QueueDialDuskSearch.lean) recovers the mask at the
next block boundary. For slots 0 and 1 the logical head is already
available from the earlier comparison against the common western
phase. Slot 2 uses that additional reading to finish the decision.
The two slot positions only need residues modulo three.

The [two input blocks](../../../Rule30/QueueDialDuskTrial.lean) produce
`010` and `100` respectively. At command 30r the encoded queues
are therefore both repetitions of `010`. The initial bits
have given way to generated data and the [entire current contact](../../../Rule30/QueueDialDuskShared.lean)
agrees, including every candidate date. Earlier histories may differ.

At the first reading time in each candidate block, the cells east
of the selected ray have returned to the installed west. The
selected ray has flipped because the masked head is zero. The
two cells used by the test are deep enough in the west that their
initial values match by spatial periodicity. This gives silence on
the earlier candidates and a trigger on the selected ray, regardless
of the mask.

## Verification and limits

```sh
lake build Rule30.QueueDialDuskResult
```

The infinite family holds for any Penta payload, including the fixed
compiled source. For arbitrary compiled inputs the usual Penta
report and cofinal retry theorems hold via the complete external
observer. The public clock, two unbounded widths, cyclic controller,
masked queue phase and report calendar remain external. The 13-cell
test alone has no such general guarantee.
