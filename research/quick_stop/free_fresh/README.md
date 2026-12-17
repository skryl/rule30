# A changing input under a steady clock

Watch [site 3](../free/README.md) every tick. Independently,
sample site **26** every eleven ticks when sites 21 through 27
supply the trial operand. These are fixed physical sites. The
site 26 samples can change long before a site 3 alarm.

After three initial misses, in **every** consecutive block of
further misses, both of these bounds hold.

| Samples | Forced observation at site 26 |
| ---: | --- |
| 11 | At least one low |
| 14 | At least one high |

The bounds apply to arbitrary eastern tails. They include
permanent waiting, for which the clock at site 3 keeps its exact
eleven-tick rhythm and the samples at site 26 change infinitely
often. The sampling phase is explicit. The alarm is the single
temporal word `11101` at site 3, checked every tick.

At any eligible trial after three misses, changing only site 26
leaves the **immediate** decision unchanged. This follows from
the [21 remaining possible operands](../free_wave/README.md).
The change can still determine a much later alarm.

## Two initial cells

Load the following positive sites low bit first, beginning at
site 1. Use the ordinary fixed western installation and a blank
eastern tail past site 337.

```
0x1aaa7940bd1535e554aff02ac21be69ab1300bf67c93a5ace24a7655d15e5fb5a919e0d77928d1aaa5a8e
```

Set site 26 to `1-a` and site 253 to `b`. This is the entire input.
After initialization every row follows Rule 30.

| a | b | Initial operand | Site 3 |
| ---: | ---: | ---: | --- |
| 0 | 0 | 42 | In phase forever |
| 0 | 1 | 42 | In phase forever |
| 1 | 0 | 10 | In phase forever |
| 1 | 1 | 10 | Unique report at tick 1286 |

On the last row the first 114 trials all miss. The operands
take 16 distinct values in those trials. At tick 1254 the
operand is 125 and site 3 breaks 32 ticks later. The a-only
row enters a proven permanently quiet set after 84 trials.

## A separate intervention after 28 misses

Start instead from `0x1aaa5a8e` with an optional single high
at site 514. Left alone, both rows keep site 3 in phase forever.
Through tick 308 the two orbits agree at every site up to and
including 205 by finite propagation speed.

On separate copies invert site 26 at tick 308, exactly once.
Both operands change from 42 to 10 and both still miss.

* Without the remote bit the edited oscillator stays in phase forever.
* With it the first 113 trials from the edit miss. The next
  operand is 125, giving the unique site 3 report 1275 ticks
  from the edit, at absolute tick 1583.

This second experiment uses a timed intervention to test how
a running trial responds. The two-cell gate above requires no
intervention. Both examples are finite and leave open whether
an unmodified input can produce an arbitrarily late first report.

## Proof and reproduction

[Fresh](../../../Rule30/QuickStopFreeFresh.lean) gives `change`, `both`,
`edge` and `waiting` in `Rule30.Quick.Stop.Free.Port.Fresh`.
[Edit](../../../Rule30/QuickStopFreeFreshEdit.lean) proves `immediate`.
[Gate](../../../Rule30/QuickStopFreeFreshGate.lean) checks the initial
cells and all four outcomes. [Contact](../../../Rule30/QuickStopFreeFreshContact.lean)
checks the second pair, the unedited clocks, the shared region
and both outcomes measured from the intervention.

For the duration bounds, take the seven operand bits and
11 extra bits for a high run or 13 extra bits for a low run.
While still waiting, site 20 supplies the [known phase](../free_lead/README.md).
At every tick allow either choice of the first unknown bit
on the east. Work backwards from all admissible final rows,
restricting each trial boundary to a miss with the prescribed
site 26 value.

[Row](../../../Rule30/QuickStopFreeFreshRow.lean) and
[Route](../../../Rule30/QuickStopFreeFreshRoute.lean) prove that every
physical transition is covered. [Count](../../../Rule30/QuickStopFreeFreshCount.lean)
checks the packed predecessor masks in the Lean kernel.
No candidate survives ten intervals for the high run or
thirteen for the low run. This counts endpoints at both ends
of each run and makes no claim of optimality.

```sh
lake build Rule30.QuickStopFreeFreshContact
python3 -m research quick_stop_free_fresh --validate
python3 -m research quick_stop_free_fresh --contact
python3 -m unittest discover -s tests -p test_quick_stop_free_fresh.py
```

The Python checks rebuild the masks and replay every tick
through tick 1759. The unbounded conclusions use the Lean
proofs of permanent silence or irreversible loss of rhythm.
