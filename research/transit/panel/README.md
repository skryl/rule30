# A write that becomes the next register's control

Two overlapping three-bit registers can pass a computed bit
**on every visit, at every sufficiently distant carry address**.
The first register uses two changing operands to update D. The
second takes that same D as the control of a conditional write and
as one operand of another Boolean gate. All three results of each
register become its next literal inputs.

There is a concrete run from one live cell. There is also an
infinite [Lean theorem](../../../Rule30/TransitPanelMemory.lean) for every
nonempty finite seed on blank backgrounds. For any chosen lower
triple, every finite word on sufficiently high storage addresses
can occur at the same handoff on the same orbit.

The choice of instructions is encoded in a **periodic schedule of
observation times**. This schedule can be set before the data are
chosen. It makes no changes to the row. The result gives physical
writes and transfers on recurring intervals. A controller that
selects the schedule from growing memory remains open.

## Follow a handoff

Ray j is physical cell j+t at tick t. On the single-cell orbit use
A, B, D on rays −36, −37, −39 and D, E, G on rays −39, −40, −42.
The two panels have spacers at −38 and −41. In the following table
each higher write feeds the *following* lower visit.

| Load ABD | Write ABD | Load DEG | Write DEG |
| ---: | ---: | ---: | ---: |
| 9,494 · 000 | 20,798 · 100 | 41,984 · 000 | 53,102 · 100 |
| 41,100 · 100 | 54,264 · 011 | 74,256 · 100 | 85,884 · 010 |
| 70,442 · 011 | 86,104 · 110 | 106,018 · 010 | 119,548 · 010 |
| 106,558 · 110 | 119,476 · 000 | 139,104 · 010 | 150,836 · 010 |
| 140,566 · 000 | 151,870 · 100 | 172,660 · 010 | 185,132 · 110 |
| 172,172 · 100 | 185,336 · 011 | 205,312 · 110 | 216,988 · 001 |

At tick 185,336 the first panel writes D = 1. At 205,312 the
second reads it together with E = 1 and G = 0. Both controls are
high. The next result clears E and sets G, which is still set at
the next load. A separate diagnostic changes only D at a first-panel
write. This reverses D at the next lower load. The lower gates then
work on the changed data.

The short numerical example has 32,768 ticks per visit and uses a
separate direct search. The uniform proof below applies much farther
from the seed.

## The operation and its limits

With the two loads of visit n taken at their respective dates, the
[example pair](../../../Rule30/TransitPanelPair.lean) implements

    A′ = NOT A
    B′ = B XOR A
    D′ = D XOR (A XOR B)
    E′ = E XOR D
    G′ = G XOR (D AND E).

D is on the same ray in both panels. The higher write of D′
precedes its lower load on visit n+1. The bits need not be constant
between observations. Every lower triple occurs in sixteen visits
from every initialization. At a high carry ray rᵢ, any of those
triples recurs with any prescribed finite word on rᵢ₊₈, rᵢ₊₉, …
by choosing the right appearance of that visit.

The upper A and B follow a fixed two-bit cycle. Their evolution
determines the toggle of D at the lower panel's own write. The
values of D, E and G are free. A [four-cell initialization](../../../Rule30/TransitPanelInstall.lean)
can prescribe all three and the spacer at any selected handoff,
leaving all other initial sites alone. The [interval theorem](../../../Rule30/TransitPanelHandoff.lean)
also works from any separately prepared copy with arbitrary D and
lower tape at the higher write. D controls E and G even on these
copies.

All levels use the same unmodified orbit for the existence theorem.
The higher stored words can coexist with a computation. Their
independent selection by this calculation uses the initial phase.
A later G cannot change an earlier A on a ray farther right.
The construction does not supply a general memory head, an exact
halt test or a universality proof.

## Instruction set

On a single panel with working sites A, B, D and spacer C, every
instruction has the form

    A′ = A XOR a
    B′ = B XOR b(A)
    D′ = D XOR d(A,B).

The constant a and both truth tables can be chosen freely. Any
finite periodic script of these 128 instructions works. Each
operation also has an independent two-input predicate f. On the
next site E, at a later sample, the row obeys

    E_new = E_at_write XOR bias XOR (D′ AND f(A,B)).

The bias depends only on the cells strictly above D at the write.
Thus changing D′ alone changes E_new exactly when the predicate is
true. The [second-panel construction](../../../Rule30/TransitPanelBridge.lean)
gives a separate, unbiased readout and retention of E. It shares
D with the first panel and permits free lower truth tables for
E and G. Its dates can depend on the original upper suffix, which
determines the first panel's two operands. They do not depend on
D, E, G or any lower data.

## Why a schedule exists

Start with a [synchronized strip](../../../Rule30/TransitPanelSync.lean) of
44,064 cells behind the left-moving edge. After at most 705,024
ticks all those cells follow a single explicit cycle of period 16
up to phase. Every right-moving receiver at least 1,410,048 sites
to the left of the initial edge crosses this strip. Starting at
phase zero leaves 32 possible offsets.

The observable three-site projection of a four-site evolution has
the form

    A′ = A XOR a
    B′ = B XOR b(A)
    D′ = D XOR d(A,B) XOR (C AND (h(A) XOR (B AND i))).

These ten binary coefficients are closed under [prepending a Rule 30
tick](../../../Rule30/TransitPanelGate.lean). The [packed kernel check](../../../Rule30/TransitPanelCheck.lean)
and its [interpretation](../../../Rule30/TransitPanelCoverage.lean) give all
1,024 maps in **each** of two consecutive intervals at **each**
offset. The intervals cover delays 0 through 9,503 and 9,504 through
21,599. Delays 21,600 through 22,015 supply all 32 required response
profiles on the fifth site. The kernel verifies the underlying
cycle and traces using integer bit operations.

Choose any positive return time P for the strict upper suffix.
The four adjacent sites return after 16P, since each new site at
most doubles a return time. At visit n the physical register has
already undergone n such P-step maps. Prepend the remaining
16 − (n mod 16) maps to the requested projection of the original
data. The result belongs to the ten-bit family. Find it once for
the load and independently for the write. This [calibration](../../../Rule30/TransitPanelReturn.lean)
allows the two dates to depend on the visit, with a period dividing
sixteen repetitions of the instruction script.

The [transfer theorem](../../../Rule30/TransitPanelTransfer.lean) shows that
the short interval from load to write acts on every raw input.
The interval from write to the next load is the identity on all
three observed bits even if the entire register, spacer and lower
tape are replaced at the write. To overlap two panels, align the
common initial reading up to a computed constant and give the lower
A toggle the value of the higher D toggle at each visit. Their
separate alignments differ by at most 17 ticks. The write always
precedes the next lower load.

## Reproduction

Import [TransitPanelMemory](../../../Rule30/TransitPanelMemory.lean). Main
theorems in `Rule30.Transit.Panel` are `Port.calendar`, `Port.instruction`,
`Port.keep`, `Port.reuse`, `Bridge.Ready.handoff`, `Bridge.transfer`,
`Bridge.install`, `Bridge.address`, `Pair.circuit`, `Pair.all`,
`Pair.recurring` and `Pair.complete`.

    lake build Rule30.TransitPanelMemory
    make orbit_fast
    python3 -m research transit_panel --all
    python3 -m unittest discover -s tests -p 'test_transit_panel.py'

The [replay](transit_panel.py) regenerates the long strip from its
shorter predecessor. With `--all`, the independent native runner
checks 2,080 selected dates for each of 32 alignments and all
sixteen four-cell inputs. It also replays the short example for
all sixteen lower assignments. That example checks actual return
intervals. The native long-strip checks cover finite crossing
windows. The infinite return and storage statements use Lean.
