# One generated bit can reverse the next append and the alarm

On the [Lace family](../../bobbin/lace/README.md), take any pair with every earlier
pair in agreement. Two successive register values on the same Rule 30
orbit equal two consecutive heads of the **third turn** of Bobbin's
queue. A one-cell change to the first read on a diagnostic copy can
reverse the next append decision and the stationary alarm, however many
checks preceded it. No command or receiver is reloaded.

## A one-pair example

Use two one-bit operands. The first source command displayed is 233.
The following table compares two runs of the **same initial row** for
input 11. On the diagnostic copy alone, invert site 260688 just after
tick 312. The program, second operand and detector remain untouched.

| Run | Head at 233 | Head at 234 | Append at 234 | First site-2 alarm |
| --- | --- | --- | --- | --- |
| Ordinary | 1 | 0 | empty | 521679 |
| Edited copy | 0 | 1 | 00110 | never |

On input 01 the same intervention works in reverse. Both experiments use
the [Weft detector](../weft_pulse/README.md) continuously from initialization.
Report when site 2 reads zero now and also twelve ticks earlier. The
raw second read occurs at tick 7488, well before any detector response.

## Register and source semantics

Write `u = p ++ [(a,b)] ++ v` with p in agreement. The source command
numbers are j+2 and j+3 for `j = Lace.locate p u`. By then two complete
turns of the binary cyclic tag system have passed. Its next heads are
a and `(!a) && b`. The phase-three rule appends a zero for a high.
The phase-four rule appends 00110 for a high. [Source](../../../Rule30/CopperSkeinSource.lean)
identifies the old tails and exact next queues in each case.

Put N(0)=0 and N(k+1)=23N(k)+4. For m input pairs, step k reads offsets
from site `8 + 2717 N(2m) − 39 N(k)` at tick `78 N(k)`. Each step is
a [three-state transformation](../../forward_loom/switch/README.md).

* Step `2 length(p)+1` loads a into the raw cell at offset 4.
* The next step, selected by b, places the new running agreement flag
  at offset 4 and the phase-four head at offset 6.

[Logic](../../../Rule30/CopperSkeinLogic.lean) gives an entire installation between
fixed periodic backgrounds with disjoint input masks. Each initial site
depends on at most one operand bit. A past disagreement is sticky. The
claim about the two heads covers every pair up to and including the
first disagreement.

## What the intervention establishes

The two live packets differ at several sites. Changing only offset 4
creates a different profile. The [one-swap calculation](../../../Rule30/CopperSkeinEdit.lean)
proves that this altered profile nevertheless resumes as the opposite
live state after 78 ticks, for arbitrary data above the packet. Its
remaining controller has been preserved. The [next readings](../../../Rule30/CopperSkeinBoard.lean)
are the new agreement flag and `a && b`.

The [all-time result](../../../Rule30/CopperSkeinResult.lean) applies even when
later pairs disagree. The edited detector fires precisely for exhaustion
of the counterfactual source with a complemented. If all other pairs
agree it always reverses the alarm. The raw next head reverses when
b is high. The detector is never restarted across the edit.

The unedited family has exact alarm equivalence and no external input
during execution. It projects selected generated heads into a compiled
register. It does not store the entire evolving queue in that register.
The schedule is finite, exponential in the number of operand bits, and
uses one possible report date per width. General halting remains open.

## Verification

```sh
lake build Rule30.CopperSkeinResult
python3 -m unittest discover -s tests -p 'test_copper_skein.py'
python3 -m research copper_skein 1 1 --stationary
```

The native AVX-512 runner checked all four one-pair inputs and their
edited copies through tick 521683. The command-level reference pops
literal symbols from Bobbin's queue. The short tests check the two
raw reads, disjoint masks and longer source examples. Lean proves the
arbitrary-length and infinite-time statements.
