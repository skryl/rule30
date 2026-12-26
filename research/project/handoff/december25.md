# Rule 30 universality handoff, 25 December 2026

**Universality remains open.** This is the evening of 25 December in US
Central time, ending on 26 December UTC. The research changes are on
`main` from [12891459c](https://github.com/skryl/rule30/commit/12891459c6a5f6c032017a870163985d0b875e9a)
through [54b635f2d](https://github.com/skryl/rule30/commit/54b635f2df8f1c7fc49937fcaff606e4d91c32f8).
The [previous handoff](december24.md) records the 199-ray bridge,
the first two live transfers and earlier negative results. The bridge
is proved. The most useful next test is to make an instruction use an
updated count again without losing its magnitude or requiring fresh
steering material.

## Which result to read first

| Track | Computing system | New evidence | Next experiment |
|---|---|---|---|
| Alarm | 199-ray bridge, four-bit register | A computed AND controls an increment and a displacement. The first low digit for unit displacement drives the same digit 628 ticks later. | Use that later value in another independent arithmetic instruction. |
| Succinct | Binary repetition trees | Two complete words suffice for a PSPACE-complete timed test and a separate fixed first report. Exact merging of the timed compiler outputs requires exponentially many code bits in the address length. | Generate an enable or return clock in the cells, or sharpen the unrestricted bounds. |
| Address | Recurrent registers | Two complete unary tables run on both inputs forever. A single address pin can select one of the two visits. | Make the same longer program run at both visits and use a live bit at the next rank. |
| Five | Five-phase Bobbin | Four launch times control two registers while preserving two earlier bits. One write travels across more than five million sites. | Determine the fourth bit or decode the relative difference into an independently usable instruction. |
| Eight | Eight-phase Bobbin and ripple arithmetic | A repeating nonlinear latch, trit carry, count of carries equal to two and a first triple-intersection signal. | Return a count-selected operation to live storage. |
| Grid | Weighted oscillator | A clean alternating strip carries an error to a fixed 11-site detector. A first break fails the required strip test on both early rays. | Design the receiver around the actual emitted pattern. |
| Logic | Five-rule queue | A generated digit fills a blank meter. Its count selects the next operation on the same operand. | Regenerate the field or its release time instead of consuming a finite sequence of selectors. |
| Integration | Explicit Rule 30 prediction | A population and a dot product drive a list of all sixteen binary functions on two physical registers. | Find growing working memory with polynomial cost and local input wiring. |

The arithmetic relay and the two-register program use separate boards.
The fixed first report and the all-time silent alarm below also have
different hypotheses. Combining the conclusions requires a construction
on one orbit.

## Alarm first

Read [the arithmetic theorem](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortApply.lean),
[the delayed result](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortMemory.lean)
and [the physical dependency](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortForward.lean).
The namespace ends in `Product.Checker.Dial.FourBit.Port.Offset`.
With a finite word w, a natural j and two independent bits p,q, put

~~~text
m = 427j + weight(w)                 a = p AND q
N = length of 88 copies of w padded to a multiple of 7
C = (61 + 88d) mod 128               R = 8885 + 481C
boot = 6 + 488N + 5046 + 344C + 976
T₀ = boot + 457 + 2552m              u = T₀ − R
T = T₀ + (29C+23)a
~~~

At T₀ the four low digits of m occupy u+6, u+5, u+3 and u, low first.
The command is at u+12. At T₀+4 read the low digit of m+a at u+10
and the complement of the next digit at u+9. T₀ does not depend on a.
At T the four digits of m+da appear in the same format relative to
T−R. Choose d from 0 through 15. A separate active-low command bit
affects two following updates, at residues 0 and 5 modulo 8. At d=0
these gates can distinguish a even when the four digits are unchanged.

For d=1 and p=q=1 the low digit at T₀+4 drives the cell at T₀+632,
u+638. With j=0 and empty w the three observed pairs (time,site) are
(13709,−5265), (13713,−5267), (14341,−4639). The ordinary run reads
111. Flipping only the early command, only the first reply, or both
in separate diagnostic runs gives 100, 110, 101, sampling before each
intervention. No ordinary computation uses these interventions.

[Parallel execution](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortChannel.lean)
runs western instructions during the arithmetic.
[Periodicity](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortForever.lean)
fixes a common pair of exteriors for a fixed offset, input width
and eventually periodic instruction supply, with j unbounded.
[Station.result](../../../Rule30/LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortPhase.lean)
has a different finite supply and a stationary 193-cell detector.
It fires only at the designated time and only for a true final result,
starting from the decision m+a>0. It permits up to four identity jobs
to align the exterior. Do not transfer that detector to the infinite
stream without a proof.

The early signal and delayed arithmetic diverge in space. Seek the
next westward consumer of the delayed low digit, with a separate
live operand. Replaying the same 128-tick clock one ray farther
failed. The 256-tick extension confused residues 15 and 31 in the
short detector search. The 29-reset suffix also loses information
under the alignment hypotheses of the [balance study](../../general/lamp_stop/CARRIER29_RIM_DUET_BALANCE.md).

## Two input models and three different uses of compression

Start with the [complexity map](../../general/complexity/README.md).
In every physical construction only Rule 30 evolves after installation.
The input language and question determine which bound is relevant.

| Input | Question | Bound in this project |
|---|---|---|
| Explicit 2t+1 cells | Central bit at t | [Uniform NC¹-hard and in P](../../general/complexity/UNIFORM.md). L-hardness is open. |
| Address tables testing digits in order | Specified output | [P-complete high first, PSPACE-complete low first](../../general/complexity/BINARY.md). |
| One literal, join and repeat tree | One initial bit at a binary index | [P-complete under logspace reductions](../../general/complexity/SUCCINCT_GATE.md). No evolution required. |
| One such tree printing the already merged timed template | Validate the layout and predict its prescribed result | [In deterministic logspace](../../general/complexity/SUCCINCT_SINGLE.md) by finite-state summaries. No arbitrary binary site or time. |
| Two trees with disjoint high sites in the prescribed templates | Timed result or first of two words at a fixed station | [Timed](../../general/complexity/SUCCINCT_GATE.md) and [first-report](../../general/complexity/SUCCINCT_FIRST.md) problems are PSPACE-complete under polynomial-time reductions. |
| Arbitrary one-tree row, binary site and time | One raw bit | P-hard already at time zero, in EXPTIME. |
| Arbitrary two-tree overlay, binary site and time | One raw bit | PSPACE-hard, in EXPTIME. |
| Arbitrary overlay, no time limit | First report at a fixed station | The template supplies PSPACE-hardness. The finite-time upper bound does not settle this problem. |

Lean checks the [compiler and cost](../../../Rule30/SuccinctComplexCompiled.lean),
[receiver](../../../Rule30/SuccinctComplexFirst.lean) and
[finite-state summary](../../../Rule30/SuccinctComplexSummary.lean).
The complexity arguments additionally use standard complete source
problems, a polynomial-time code printer and workspace accounting
in the notes. The description can be tiny compared with the physical row.
For example, the **binary length of the physical width** for the
small formula ∀x.x is 7,886 bits. Native tests replayed small record
examples. The formula theorem covers the much larger rows.

The fixed station watches −10985 through −10970. The first of
`0010100011111001` and `1010100011111001` decides true and false,
respectively. One tick later site −10984 gives the answer. Later
occurrences remain unrestricted. Installing the full receiver costs
only a fixed head plus a binary repetition of a 14-cell tail.

**Do not try a generic merge again.** For an m-address-bit NOR
compiler the [exact row bound](../../../Rule30/SuccinctComplexIncompressible.lean)
is 191720L ≥ 2^m−1 for any one-tree code of length L. This is
unconditional. The [periodic example](../../../Rule30/SuccinctComplexSeparation.lean)
uses periods 2^m and 2^m+1. The extension to the first-report
records is a paper argument. An encoding that changes the row and
preserves the answer is a different problem.

Keep a dedicated complexity track. Try letting the dynamics generate
the sampling pattern. A fixed-period mask on the regular template
can be absorbed in the finite-state summary. Check the transition to
a growing unary period and then a binary period. A general upper
bound needs a proof for arbitrary layouts. For exact all-time silence,
investigate a compact spelling of the [inverse checkerboard guard](../../bobbin/logic_return/Prime.md).

## Physical programs and the explicit lower bound

The [dot-product program](../../general/complexity/DOT_PROGRAM.md)
uses K=weight(w)+Σ xᵢyᵢ. A zero test can change the order of two
reads and the first reply can control a write. Another board turns
K>0 into the first argument of a program on two registers.
[PairGate.physical](../../../Rule30/SuccinctBalanceCheckPairRead.lean)
reads actual sites i and i−4 at the end of every prefix. All sixteen
two-input tables work, taking four to twenty ticks each. The eight
affine tables preserve the second bit. The others clear it. Once the
program and second bit are fixed, each initial cell depends on at
most one of the remaining input bits.

The [six-site search](../../general/complexity/dot_pair.cpp) reached
2,504 simultaneous images of four starting states and 40 distinct
maps returning to standard form. Both SIMD backends agree. These
counts apply only to these guards and this six-site code. A larger
register or different return convention is the next experiment.
The command field can depend on earlier commands. This finite
construction does not supply growing addressable memory.

For L-hardness, retain the [uniform projection](../../general/complexity/UNIFORM.md)
discipline. Seek polynomially many distinguishable states with
polynomial length and time and a suitably weak reduction from
deterministic reachability. The [four calls per midpoint](../../general/complexity/ROUTE.md)
still give quasipolynomial cost. [Shared parity masks](../../general/complexity/MIX.md)
have additional nonuniformity. The [30-state spacer](../../general/complexity/SHIELD.md)
still costs exponentially much. Merely computing a polynomial-space
answer on a compressed exponential strip does not advance this bound.

## Address and the two launches

Read the [two successive selectors](../../coupler/stripe_select/BANK_VOTE_EAST_RULER_PROGRAM_DRIVE_RETURN_SELECTOR.md)
and [shared program](../../coupler/stripe_select/BANK_VOTE_EAST_RULER_PROGRAM_DRIVE_RETURN_DISPATCH.md).
Ray i means site t+i at tick t throughout this section. The five
rays −34 through −38 supply operands every 8192 ticks. On the same
board, ten-bit blocks at ranks 141+139i can execute on evolving data.
Every 1024th launch of a block restores its literal requests. The rank-k
interval is 64 × 2^k. The quadratic bound for the description leaves
the physical size, marker search and delay potentially exponential.

A 45-site word on −44 through 0, with blank exteriors, realizes
any pair of unary functions u,v on **both** inputs. Write P=1048576m.
At P+988 the input s is high, and at P+9180 it is low. Ray −38
supplies s, ray −41 carries u(s) three ticks later, and ray −44
receives v(u(s)). For one subfamily only the three initial cells at
−41, −43 and −44 vary. The answer dates are P+993 and P+9186.
An address pin selects which launch is sensitive to the data pin.
Another pin complements both replies.

An extension of n additional tables can be calibrated on either
launch every 1048576 × 4^n ticks. Both replies enter the extension,
but only the chosen one has the prescribed tables. Seek new launch
dates or change the target rays. At the tested dates the fixed
mask search reached 38 of 64 triples. The survey of 32 seeds covered
54 of 64 triples and 174 of 256 quadruples. These are experimental
limits on that search. Preserve the current operands when moving the
result into the next rank.

## Five-phase Bobbin

The [two generated bits](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN_TARGET_FUSION.md)
u,v supply both a choice of register and a payload. In the
[fourth-register extension](../../bobbin/relay/TWIN_GATED_PARITY_WAVE_WAKE_PORT_MIX_CHAIN_RETURN_TARGET_FOURTH.md)
the third register E receives r = a XOR f(u,v) at +1 and
r XOR u XOR v at +7. All sixteen functions f are available.
The bit a starts at the complement of the third input and alternates
on successive visits twelve ticks apart.

After settling, each group of six ticks sends B to its complement,
E to E XOR B, and F to F XOR NOR(B,E). Thus ((−B−2E) mod 4)+4F
decrements modulo eight. The candidate F rays are 1152527 and
5733981. A proved 40-tick return extends through 5,733,976 rays.
With sufficient preparation, launch offsets of 60 and 120 ticks
control E and the relative polarity of F while preserving u,v.
The absolute baseline of F is unknown. Determine it or use a
difference that cancels it. A new command must come from the
computed data if this cycle is to support a changing program.

## Eight-phase Bobbin and the three-word sum

The [WestEight cycle](../../bobbin/relay/TWIN_GATED_WEST_EIGHT_LOGIC_LATCH.md)
repeats 2720023636363636, one command per eight ticks. The live
register x becomes (NOT x) AND (a OR b) every 128 ticks on the
armed launch. Starting at phase 14 gives the [short adder](../../bobbin/relay/TWIN_GATED_WEST_EIGHT_LOGIC_HIERARCHY.md).
Carry and sum appear at ticks 400 and 656. A separate extension
uses the result and a fourth input. The moving read sites are
external observations.

The [three-word ripple](../../general/complexity/TERNARY.md) uses
a separate board. A trit carries the sum into the next record at
every digit, including the zero suffix. A second layout counts
outgoing carries equal to two. Encode each triple as x100, y100,
0z00 and zero-extend the words individually. For j=4i+1 at
t=116796+137904j, site t−165293−195134j is high exactly if i
is the first triple intersection. All later tests are low.
One receiver clips the count at five. A finite prepared continuation
can use a zero test to add again. The next goal is a live return
from the count to a register that chooses the following command.

## Grid and a stationary receiver

The [receiver](../../../Rule30/SuccinctWestCubeBreakStripe.lean)
takes a wrong cell at −d and an alternating run ending high at zero,
with d at least 45. Its first report at sites 0 through 10 is
`00101010101` at tick d. The [weighted oscillator](../../general/grid_revisit/MAJORITY_SCAN_STRIPE.md)
cannot directly supply that clean strip on either eastward ray
from the first broken pair at delays 0 through 6. This holds for
every positive count with a low marker and enough retained memory.
For first changed offset J at least 6 the exclusion extends through
delay 13.

On the seven-weight board, AVX-512 and AVX2 agreed on 130,302
samples across 127 nonzero assignments, both rays and delays 0
through 512. The longest observed alternating run was twelve cells,
including a case at count 32 and delay 262. The larger range is
experimental. Seek a detector for the actual emitted words or
add a local guard to the [scheduled station](../../general/grid_revisit/MAJORITY_STATIONARY.md).
An externally timed sample still needs a physical signal that
qualifies the visit.

## Logic and the five-rule source

The [meter](../../bobbin/logic_return/TrioMeter.md) begins with no
marks. The same text operates on inputs 25z+1 and 25z+3. Both
produce 10z+1. The phase history writes three or four marks by
sweep 300, then fifteen or sixteen by sweep 336. The read consumes
the field in ten sweeps. With identical arithmetic operands, the
two control states give 6z+3 and 4z+1 respectively at sweep 901.

Another [continuing trajectory](../../bobbin/logic_return/TrioMotion.md)
selects a repeating 4,2,0,0 sequence or growing markers. Compressed
source replays of 31 and 33 through 382 sweeps have 1,847 and 169
high bits. These are results for a five-rule queue. A physical
Rule 30 implementation remains open. Seek a generated release time
or a new field written by the preceding read. Supplying a finite
sequence of selectors at startup retains an execution horizon.

## Verification and restart

The research interval above adds 660 Lean modules and 3,412
dependency checks. Each group was compiled and audited during
integration. A second run imported all 660 together and checked all
3,412 names. The only foundational axioms reported were
`propext`, `Classical.choice` and `Quot.sound`. The 54 changed Python
test files have 243 cases, including 15 optional physical replays.
Use both accelerated backends when extending a search. Keep
diagnostic interventions separate from the ordinary orbit.

The [book](../../../paper/README.md) now covers these results on
pages 323–331. Run `make book-check` for the 334-page PDF, 255
studies and 433 laboratory links. For a repository-wide check,
build the complete root module and run the namespace and audit
files as in the [build guide](../../../guide/build.md). The
combined check of this interval alone does not certify older
imports or the full repository.

Start the next session with the delayed arithmetic and the
two-tree bounds. Keep the explicit prediction route separate.
Review the failed launches, oscillator delays, exact merging
bound and reset argument above before extending the searches.
