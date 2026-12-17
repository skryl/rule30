# Two contacts and the site-2 oscillator

`Duo.code` emits the input family `ab0^n` at site 9 in
`16951 + 2n` cells. The left tail has period 143 and the right
tail is blank. Only site 16835 contains the first bit and only
16830 contains the second. The trailing zeros extend a fixed
alternating stripe by two cells each. Other tail contents are
ignored. These claims concern this input family.

At site 2 read the temporal word `01111011111` in ordinary
ticks from time zero. Its least period is eleven. Compare the
current value to its value eleven ticks ago. If either head is
one, the first mismatch is a missing high on tick 33754 and
the first spatial `0011` at sites −2 through 1 follows on tick
33755. If both heads are zero the oscillator continues forever.
`Duo.System.ordinary` and `Duo.System.heartbeat` prove these
column results. The time in the theorem describes the outcome.
The detector just compares the two samples.

The two physical pulse sites are 16804 at tick 111 and 16799
at tick 151. Each pulse feeds its immediate eastern neighbor
on the next tick, with opposite polarity. Toggling either pulse
only changes this neighbor in that next row. The first carries
the complement of a. In ordinary use the second carries the
complement of b. Editing the first changes the later control
from b to `a OR b`.

The full histories in `Duo.System.clock` give this table of
conditions for a missing high. On a miss each column continues
with least period eleven forever. The original phase and date
apply across all interventions.

| Complemented pulse | Missing high |
|---|---|
| Neither | a OR b |
| First only | (NOT a) OR b |
| Second only | a OR (NOT b) |
| Both | NOT b |

With a high first control, the second pulse has no effect on
the ordinary verdict. After editing the first pulse, editing the
second switches the verdict. The diagnostics are separate runs.
Editing the raw second launch preserves the first control,
complements the second, and has the same verdict as editing the
second pulse.

`Duo.contacts` proves both inputs are actual Queue rays. The
moving period is two. The first launch is at tick zero. Under
the empty single-phase appendant the second launch is at tick
two when a is one and tick six otherwise. A three-bit header
on the same board reads 101 and supports a productive single
phase. When a is zero its second launch is still at six.
When a is one, that first launch already marks, and the later
productive second launch is read correctly by the Queue parser.
The tick-two diagnostic in this case tests the pure deletion
timing. The parser uses its supplied shape and epoch. No
parser enters the column test. `Duo.alarm` concerns visiting a
marked one, not emptiness. It covers two independent input
heads, with no claim of unbounded feedback or universality.

`FieldTap.heartbeat` also covers any single addressed Queue
launch. Its installation uses the selected launch time T.
The missing high is then at `314 + 209(T+24)` exactly on a
qualified one. Editing the first pulse inverts this condition
and editing the second suppresses the break forever.

Run `python -m research compass_bell_crest_tempo_field_duo 1 0 --diagnostic`
to check all five interventions including the ordinary run.
The numerical check ends 22 ticks after the expected break.
The all-time claims above are Lean theorems.
