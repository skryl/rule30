# A live gate controls the whole outgoing scan

Index rays westward from the moving eastern edge. Ray i at tick t is
the physical site t−i. All layouts here have zeroes east of site zero.

## The clock experiment

Write a, b, 1, 0 on rays 0 through 3. The rest may be arbitrary.
[Shadow](../../../Rule30/BobbinRelayShadow.lean) proves that, at every
tick, every ray i ≥ 3 depends on a and b only through their AND.
The three false cases have identical downstream histories. The AND
itself appears on ray 3 at ticks 2, 6, 10 and so on.

On a blank continuation the three false cases give the single-high
orbit displaced two rays, throughout that region. The true case gives
the same orbit one tick ahead. [Timing](../../../Rule30/BobbinRelayShadowClock.lean)
shows that on every tick 2ᵈ−1 the interval 3 ≤ i < d holds the NAND.

[Growth](../../../Rule30/BobbinRelayShadowGrowth.lean) uses the
[existing period doublings](../../general/ring_scan/README.md). For
every k there is a shared observation window. Its least spatial period
is 3·2ᵏ for 11 and 6·2ᵏ otherwise. One specified raw site in that
window also displays the AND. The bit changes when an actual period
doubling reaches the observation window.

## A separate layout for program execution

Pack the constant 0x31c004 with its low bit at site zero, counting bits
westward. Put a,b at bit positions 0,1. Place **any independent binary
tape** starting at bit 30. Site zero on tick four is now the AND of a
and b. With blank tape this one generated contact controls raw copies
on every ray from 30 through d−1 on every tick 2ᵈ−1, indefinitely.

The more general theorem on arbitrary tapes uses three carry states,
numbered 0, 1 and 2. Start in 2 for a high contact and 0 otherwise.
For each tape bit take the new state from this table and emit 1 just
when that state is 2.

| Old state | Bit 0 | Bit 1 |
| --- | --- | --- |
| 0 | 0 | 2 |
| 1 | 2 | 0 |
| 2 | 2 | 1 |

On tick 2ᵈ−1, ray 30+i contains the emitted bit for input i whenever
30+i < d. The inverse scan describes the raw forward orbit. A separate
copy with only site zero on tick four replaced by v gives the same
formula with v selecting the starting state. In particular all three
false AND inputs behave identically at the outgoing scan, even in
the copies.

* [Control](../../../Rule30/BobbinRelayShadowControl.lean) verifies
  the contact and four-tick preparation.
* [Join](../../../Rule30/BobbinRelayShadowJoin.lean) checks the eight
  combinations of a,b,v and proves the handover for every input tape.
* [Program](../../../Rule30/BobbinRelayShadowProgram.lean) gives the
  physical output dates and the one-site test.

## A dense chain of independently writable records

Use 32 cells per instruction starting at ray 30. Put the literal operand
in one site of each mask. Each result q becomes the argument of the
following Boolean operation. The first q is the AND supplied by the
header.

| Operation on q and operand | Mask | Operand offset |
| --- | --- | --- |
| AND | 0xdf907 | 7 |
| NAND | 0x38fe1c | 8 |
| OR | 0xefc1c0 | 5 |
| NOR | 0x6fc1c0 | 5 |
| XOR | 0x77cc0 | 5 |
| XNOR | 0x37cc0 | 5 |

Each operand is copied to offset 9 on tick four. For zero-based
instruction j, this is the physical site −35−32j. Simultaneously,
the header writes its AND at site zero. Choose any subset of these
generated contacts and replace them in a copy of the orbit. The entire
subsequent scan then agrees with evaluation using exactly the changed
operands and starting state. This sensitivity result holds even when
every contact is replaced.

After n instructions read ray 29+32n at tick 2ᵈ−1 for any d ≥ 30+32n.
The same row contains the outputs from all preceding instructions.
Finitely many instructions suffice with blanks beyond them. A fixed
periodic program also gives an infinite sequence with a periodic
initial exterior, without increasing the gaps between instructions.

[Record](../../../Rule30/BobbinRelayShadowRecord.lean) verifies the
transfer tables. [Chain](../../../Rule30/BobbinRelayShadowChain.lean)
composes them on an arbitrary stream. [Loop](../../../Rule30/BobbinRelayShadowLoop.lean)
proves the raw run, the exact set of edits in a test copy and the
finite truncation theorem.

## Reproduce

```sh
make orbit_fast
lake build Rule30.BobbinRelayShadowGrowth Rule30.BobbinRelayShadowLoop
python -m research.bobbin.relay.bobbin_relay_shadow
python -m unittest discover -s tests/python/bobbin -p test_bobbin_relay_shadow.py
```

The direct simulation verifies a shorter 8192-tick return on the first
31 rays, including the modified copies. The longer chains are checked
with the equivalent five inverse scans from tick four.

## Scope

The six operations carry one bit across record boundaries. Increasing
the read dates gives a chronological list of prefix results. All of
those results also appear simultaneously on a later row. The intervention
theorem applies to the generated contacts on tick four. It does not
establish that a later prefix output, changed alone, steers the next
instruction. The clock experiment and the program layout use distinct
seeds. An unbounded feedback mechanism and an intrinsic halt alarm are
still open.

[Recursive control](RECURSION.md) connects each block result to the
next scan on an ultimately periodic program supply.
