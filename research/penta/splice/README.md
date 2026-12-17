# The register writes a command bit

A single finite patch between two zero backgrounds runs any finite
list of OR and NOR operations on a one-bit accumulator. In every
operation, a newly computed bit **is the high bit of the next
19-bit instruction**. The ordinary orbit uses no edits. An
independent intervention theorem shows exactly what happens if that
one cell is set to either value.

This gives a physical connection across the old command boundary in
[Drive](../drive/README.md). It does not close the loop for the growing
queue in [Rail](../rail/README.md). There is one writable bit here. The
operand and the choice of OR or NOR still come from the installation.

## One 65-tick operation

At the start of an operation, let d be the accumulator, b the
incoming operand and p the mode. Let c = b OR d. Sites increase to
the right. The lowest numbered site of a word is its least
significant bit.

| Tick | Sites | Word or bit |
|---:|---|---|
| 0 | −19 through −1 | 140453 + 262144 b |
| 0 | 0 through 7 | 50 + 128 d, the five-phase packet for phase 3 or 4 |
| 13 | −6, −5, −4 | 0, 1, c |
| 13 | −22 through −4 | 143577 + 32 p + 262144 c |
| 26, 39, 52 | Starting at −28, −34, −40 respectively | 140453, 19 bits each |
| 65 | −27 through −20 | 50 + 128 e, where e is c for p = 1 and its complement for p = 0 |

At tick 13 the new data origin is −3. The previous frame placed it
at −6. This shift exposes three cells to the incoming command and
lets the other cells continue as data. The mode appears at −17.

[Join](../../../Rule30/PentaSpliceJoin.lean) proves the fit for every valid
input and arbitrary eastern continuation. A shorter shield protects
the unread control tape even when the high bit changes.
[Pass](../../../Rule30/PentaSplicePass.lean) checks all sixteen combinations
of operand, register, mode and supplied high bit, including
counterfactual values. [Result](../../../Rule30/PentaSpliceResult.lean)
identifies the edited cell in physical coordinates. Changing that
cell alone always changes the output bit.

## A whole program

Each successive origin lies 27 sites farther west and 65 ticks
later. [Patch](../../../Rule30/PentaSplicePatch.lean) bounds the initial
support for n operations by −92n through 7. The same western tape
works for both starting values. They differ at site 7 alone.
[Trace](../../../Rule30/PentaSpliceTrace.lean) proves the command and
register readings for every split of the program into a prefix
and remaining operations.

In the example below each pair gives mode followed by operand.
The second run flips just the first generated command at tick 13.
The two results stay different until the OR with 1.

```sh
make preload_fast orbit_fast
lake build Rule30.PentaSpliceTrace
python -m research penta_splice 00 10 10 11 00
python -m research penta_splice 00 10 10 11 00 --edit 0
python -m unittest discover -s tests -p test_penta_splice.py -v
```

The runner constructs the initial western tape backwards without
knowing d. It evolves the seed once, reads the entire command at each
handoff and checks the result against the Boolean computation.
