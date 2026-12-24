# A recurring gate on three rays

A finite [Forge](../stripe_forge/) field between two copies of the same
alternating background carries a phase register and two literal input bits.
Their roles are distinct. One is an accumulator and the other selects
whether incoming bits can affect the next write. Both distinctions persist
through every intervening tick. This version of [Bridge](../stripe_bridge/)
also proves a limit on using the gate to read the growing western region.

## Physical operation

Use the Forge precursor with second operand 1. Pick one of two offsets
`v = 0, 1`. Load `d,q` into the two adjacent initial cells at `15+v,16+v`,
originally both zero. Read three adjacent cells at `15+v+t` through
`17+v+t` on row `t`, calling them A, Q and P. Ordinary Rule 30 gives

    A(t+1) = A(t) XOR (Q(t) OR P(t)).

The readout follows the cells. It never writes or chooses the next action.
For the same phase and offset, changing d alone complements A at **all**
ticks and changes nothing to its east. Changing q complements Q at all ticks
and leaves P and the entire region east of P unchanged. Q need not equal q
on every intervening row.

Before the phase register arrives, three things happen.

* Six fixed sites compute Boolean functions of the literal pair. In
  (tick, site) order they are XNOR (2,17), XOR (7,19), NAND (8,21),
  OR (10,17), NOR (10,22), AND (13,19).
* On row 4 the first departure from the background is at 14 if d is
  high, at `14+v` if only q is high, and at 17 otherwise. The far edge
  is independent of both. The actual physical separation changes.
* From row 4 for the full flight of T ticks, Q is q and P is zero.
  Each update holds A for q low and complements A for q high. The
  starting value is `d XOR (v AND q)`.

## Programming a finite list

Write L(k) for the offset of counter tap k. At tick
`T+5+floor((L(k)-1)/2)`, choose the offset `v = (L(k)-1) mod 2`.
That gate has Q equal to q again, and P holds command k. For q low, the
command selects hold or complement. For q high, the gate complements A
regardless of the command. The same effective phase compiler works for
all four settings of d and q. Adding `2^k` to the phase flips pin k
and preserves each lower pin, giving the compiler by induction.

The taps after the first three arrive after the original eight-pair
reset time. Of the first 2m such taps, at least m use one common
offset. Choose that offset once at setup. A register of 2m+3 bits
therefore suffices to realize any prescribed m-command list on a
single gate. At least one of the two offsets also has unbounded capacity
across register sizes. The latter existence proof does not identify it.

The high taps specify a subsequence. Other ticks are real updates, too.
For any one selected crossing, the compiler and the two input bits can
realize every combination of old A, Q and P. The old A values at all
crossings cannot be chosen independently by this argument.

## What repeats and what grows

If the initial eastern defect is at R, a sufficient period of every
eastbound ray with starting site at least zero is `2^(R+1) * 2`. The
whole trace, including flight, intervening ticks and the selected
writes, repeats on these rays. The proof uses the alternating eastern
exterior and at most one doubling for each extra ray to its west.

On this very orbit the span between the western and eastern defects
eventually exceeds **every** fixed bound. There are arbitrarily deep
western 0010 to 0000 spacing commands. More precisely, choose any tick,
any westward extension h of the observed rays, and any desired increase
in span. At some later tick the span has increased by more than that
amount, yet the entire future of every ray starting at or east of
`-h` is identical. This holds even for a tick chosen at a particular
write. No function of that future alone recovers the span.

Thus the writable gate and growing interior coexist. The fixed ray
gate has no feedback from sufficiently deep interior data. The program
is finite and compiled at setup. Autonomous renewal of the logical
program from growing memory remains open.

## Verification

The Lean target is [CouplerStripeValveResult](../../../Rule30/CouplerStripeValveResult.lean).
Its main theorems are `Rule30.WriteChain.Valve.programmable` and
`fixedLocation`. See `Stream.inputs` for single-write control and
`separation` for the future-trace obstruction.

    lake build Rule30.CouplerStripeValveResult
    make orbit_fast
    python3 -m unittest tests.python.coupler.test_coupler_stripe_valve
    python3 -m research.coupler.stripe_valve.coupler_stripe_valve

The independent forward replay checks each row of all three rays through
the last write, the six fixed-site results, both markers, all input pairs
and all phases. The default three-bit run obtains all eight pin words,
with initial phases 6, 2, 0, 4, 3, 7, 5, 1 in lexicographic pin order.
Use `--width 4` for the longer replay including the first high tap.
The infinite recurrence and separation claims come from the Lean proofs.
