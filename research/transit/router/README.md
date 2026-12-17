# A recurring chain of programmable pulse sources

A finite Rule 30 patch can contain **any finite number of successive
pulse selectors** followed by an unbounded register. At each selector
a [scan](../../watch_head/contact/README.md) crosses an input bit. Its write,
with a fixed possible inversion, becomes the input of a literal XOR
gate. A second cell supplies a program bit. The gate writes its
answer over the program bit in one tick. A one there starts the next
scan. The program bit returns for the next gate.

There is an end-to-end theorem. After a delay shorter than four
terminal periods, **every** terminal gate is the last gate in a
complete chain. Each intermediate gate in that chain is both the
recipient of one pulse and the source of the next.

The program can be read from any row on the run. It determines the
locations, delays and polarities of the gates. The last selector
can independently choose whether a zero or a one at its input
enables the final scan. An enabled scan increments the whole high
register. A suppressed scan leaves its value unchanged.

The limitation is the alternating input at each selector. Every
second gate enables its source. For a given program and terminal
selector the logical state still has an integer rank increasing
by one. The construction has no branch from the high register to
an earlier gate and no general halting test.

## A chain ending in a four-address carry

Choose program `01`, terminal selector 1, initial input 0 and high
register H = 5. The six gate bits, including record markers and the
terminal selector, are `101101`. A ray j denotes site j+t at tick t.

| Gate tick | Input ray | Program ray | Incoming write tick and bit | Input | Program | Output one tick later |
| ---: | ---: | ---: | --- | ---: | ---: | ---: |
| 1,085 | −4 | −5 | | 0 | 1 | 1 |
| 1,100 | −7 | −8 | 1,087 · 0 | 1 | 0 | 1 |
| 1,163 | −13 | −14 | 1,104 · 0 | 0 | 1 | 1 |
| 1,289 | −15 | −16 | 1,165 · 0 | 0 | 1 | 1 |
| 1,541 | −17 | −18 | 1,291 · 1 | 1 | 0 | 1 |
| 2,048 | −20 | −21 | 1,543 · 0 | 0 | 1 | 1 |

During this chain the first selector continues to run every four
ticks. The later periods are 16, 64, 128, 256 and 512. The table
follows one complete sequence of transfers among those visits.
At the second selector the input is the complement of its incoming
write. The other four transfers preserve the write's polarity.

The terminal pulse at tick 2,049 crosses rays −23, −24, −26 and
−28. It changes H from 7 to 8. At tick 2,560 the terminal gate
instead sees input one and suppresses the next pulse. The program
cell at −21 still returns to one.

## A single stage

Let a be the first one of a seed, with blank cells to its left.
Work in right-moving coordinates. Suppose all rays from a rightward
return after p ticks, where p is a positive power of two with p ≥ 2.
The root uses one live cell and p = 2.

For i = 0, 1, 2 let Jᵢ be the rightmost change after p·2ⁱ ticks.
These rays decrease strictly. Three consecutive cells cannot serve
as these three rays. Otherwise the upper two cells run through
all four assignments in four p-tick steps. XOR the observations
of the next cell across those four steps. This quantity complements
at each ordinary tick, since OR has odd weight on the four pairs.
An even number p of ticks restores it, so the third cell cannot
have changed after 4p.

Choose i = 0 if J₁ < J₀−1, and i = 1 otherwise. Put

    J = Jᵢ          D = cell on J
    P = p·2ⁱ        U = cell on J+1
    Q = J−1         B = cell on Q

D complements after P ticks. U returns then. B returns after
2P ticks because Q lies strictly above the next carry. Write
δ(t) = B(t) XOR B(t+P). Its exact recurrence is

    δ(t+1) = δ(t) XOR NOT U(t).

U must sometimes be zero, since otherwise D would complement at
every tick and return after the even period P. The P-periodic δ
therefore has a transition from 0 to 1. At that phase U is zero
and B returns after P ticks. This is the gate. The next tick writes
B XOR D into B. The compiler searches times 0 through 2P−1 to find
the phase.

Assign either bit b to B and choose the first phase of D to be
NOT b. Take the enabled output with all cells below Q blank as the
next seed. Its first one is at Q and its period is 2P. Repeat for
the next program bit. The earlier gates continue on their original
rays, with an initial phase shift. Each new period is twice or four
times the preceding one.

## Following a physical transfer

Every pulse or every second pulse of the preceding stage reaches J,
according to i. The crossing writes the complement of the tested
bit. At a fixed delay before the following crossing, D is that
write XOR a constant determined by the base. B is the restored
program bit b. Thus the one-tick gate can pass or invert the received
bit. Its output is the next scanner source. The intermediate
cells may change between observations.

An arbitrary lower tape is allowed in the local transfer theorem.
At a crossing the program can be encoded across both cells. Its
value is B XOR (δ AND D) XOR a fixed bit. Both logical inputs can
be installed independently. If δ is one, flipping D alone at the
crossing also changes the encoded program, canceling the effect on
the next pulse. If δ is zero, changing only D reverses that pulse.
At the gate itself B holds the program literally, and changing D
alone always reverses the output. These sensitivity tests are
separate from execution of the encoded program.

## Complete state and timing

Encode each data bit as `1` followed by the bit. Append a single
`0` to end the list, then the terminal selector b. Every finite
binary program is permitted. On each stage the window from Q through
ray zero identifies both the selector and its exact clock phase.
The input ray has shortest return 2P together with all higher rays.
If two programs agreed through Q, the input phases would therefore
agree modulo P. Advancing to a common gate would expose both program
bits on that same cell. The two bits must coincide. Reading the
windows successively determines the full program without its length.

Let d denote the terminal input, H any natural number and P the
terminal gate period. Use the final seed at phase

    P·(2H + (d XOR b) + 1) − 1

as the initial patch. Its exterior is blank on both sides. Each P
ticks the complete row advances to the encoding of

    d′ = NOT d
    H′ = H + (d XOR b).

Every finite precision of H is recoverable from a gate row. The
terminal gate and its enabled subset each have exact finite tests
on all rows of the execution. A suppressed output means this
specified pulse is absent. Rule 30 continues updating every site.

## Verification

Import [TransitRouterRoute](../../../Rule30/TransitRouterRoute.lean). In
`Rule30.Transit.Router`, the main end-to-end results are `chain`,
`forever`, `stages`, `serial`, `operation`, `trajectory`, `bounded`,
`unique`, `reads`, `exact_turn`, `exact_fire`, `memory` and `written`.
See also the [gap proof](../../../Rule30/TransitRouterGap.lean), the
[phase search](../../../Rule30/TransitRouterPhase.lean), the
[transfer](../../../Rule30/TransitRouterWire.lean) and the
[independent input tests](../../../Rule30/TransitRouterEdit.lean).

```sh
make orbit_fast
python3 -m research transit_router --all
python3 -m unittest discover -s tests -p 'test_transit_router.py'
```

The AVX-512 replay checked all 60 combinations of programs through
three bits and terminal input pairs at H = 3, plus the six-gate
example and separate two-cell installations. These finite runs
exercise the same clock and physical gate definitions as the
general Lean proofs.
