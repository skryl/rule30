# Forge writes a packet queue during the first pass

[Trigger a mark with a generated one](https://rule30.computer/#circuits?demo=growth&mode=forge&t=1699) ·
[Add a zero and keep writing](https://rule30.computer/#circuits?demo=growth&mode=forge&word=010100&t=1971)

Use the fixed cyclic tag program **(11, 01)**. A zero removes a
letter. A one also appends the two bits of the current rule. The
target is **issuing 11**. A literal 11 in the input does not by
itself count as a write.

For every finite binary input, watch **11011110011 at sites −10
through 0** on every ordinary Rule 30 tick. The word appears
exactly when the tag run has some command that issues 11. There
is no measurement, change of rule or scan counter in the alarm.

This is a reachability result for one table. A nonempty input
containing a one never exhausts the tape. The written mark and
ordinary tape exhaustion are distinct questions here.

## What is stored where

Let `n` be the initial length and number the original letters `i`
from zero. Write `d = −64` if both n and i are odd, and zero
otherwise. The sender head `q = −272n + d` stays fixed for even n.
For odd n it alternates between the same two sites throughout the
pass. The receiver uses only 0 and −64 on all inputs.

At `T = 272i` the following sites supply the command. Let `a` be
one for an even slot, zero for odd, and let `b` be the input bit.

| Tick | Physical position | Value |
|---|---|---|
| T | q−9 | a |
| T | q−3 | NOT b |
| T+7 | q | b |
| T+9 | q | a AND b |
| T+9 | q+2 and q+6 | b |
| T+272n+9 | d | a AND b |
| T+272n+9 | d+6 | b |

Thus a vacant output slot is 00. An occupied one contains 11 or
01 at q and q+6. In the first lane, the three cells feeding q on
tick T+8 are `a OR NOT b`, `NOT b`, `NOT b`. The ordinary local
rule gives the conjunction.

At tick `272k+9`, every already issued packet i can be read at
`272(k−n−i)+d` and six positions higher. At k = n this single row
holds the entire generated list. Concatenate the nonvacant slots in
order and the result is exactly the tag tape after n commands.
For k ≤ n the unread input followed by the first k packet slots
likewise gives the source tape after k commands. The clock itself
advances all the records toward the receiving head in order.

## When the alarm sounds

| Initial command | Condition | Report tick |
|---|---|---|
| Writes 11 | b = 1 and i even | 272(n+i)+9 |
| Writes 01, whose second digit issues 11 | b = 1 and n,i both odd | 272(n+i)+67 |
| Any other case | | Never from this record |

All appendants have length two, so their initial phase on the next
pass is n modulo two. If n is odd, the second digit of every 01 is
therefore a one in phase zero. For its precise command number, let
m be the number of ones strictly before i. That digit issues 11 at
source step `n+2m+1`. At the receiver the 01 is present at sites
−64 and −58. After another 57 ticks sites −1 through 1 are 100.
One tick later sites −1 and 0 are 11 and the whole alarm word is
present. If n is even and every one is in an odd slot, all later
01s end in odd slots again, giving indefinite unmarked writes.

For example, on **01010** the only nonempty first-pass writes
are 01 from records 1 and 3. The first marked source step is 6.
The two physical matches occur at ticks 1699 and 2243. On
**010100** the sender also writes two 01s and the run keeps
writing 01 forever. The detector never fires.

For odd words whose ones all occupy odd slots, the first issued
11 comes at step n+1, after the entire initial pass and one
generated zero. The physical first match depends on the position
of the earliest one. On inputs mixing the two report types the
physical order follows the original records. For example **011**
reports source step 4 before step 2. The guarantee concerns
reachability and the exact displayed report times.

## Changing one cell

These are separate diagnostic runs. All other cells stay untouched
at the edit, and ordinary Rule 30 runs afterwards.

* Replacing a raw input changes just its single initial cell
  `−272(n+i)+d−3`. The same replacement at q−3 on tick T
  gives exactly the ordinary orbit of the revised input from T on.
* On a direct 11, turn off the first newly written bit at q on
  tick T+9. That record now carries 01 at every subsequent port.
  Exactly this report disappears. Every other report keeps its date.
* On the delayed route change the inverted copy of the live second
  bit at `−272n−50` on tick T+17 from zero to one. Again exactly
  this report disappears, with no new matches at any later tick.
* On the earliest delayed route, instead change the high second
  digit itself at q+6 on tick T+9. The rightmost difference reaches
  site 0 on the original report tick. The complete eleven-site
  pattern remains absent through that tick. This last diagnostic
  has no all-time guarantee.

## Scope and verification

The seven 272-cell strip templates have a 17-tick cycle in the
frame moving one cell east per tick. The encoder chooses a template
from length and position. It sets only one literal cell from each
input bit. All inputs share the same 272-cell exteriors. Each
gate recurs on a moving strip, so its output pattern is also
available at earlier phases elsewhere. The proof locates an
ordinary gate evaluation at the sender and checks delivery after
a full sweep. It makes no claim that this is the first occurrence
of the moving pattern. There is no feedback from the detector to
the sender or autonomous reuse of the same queue for unlimited
passes. General cyclic tag halting remains open.

Import `Rule30.ForwardLoomForgeResult` and open
`Rule30.ForwardLoom.Forge`. The main entry points are
`physical`, `generation`, `Late.source`, `Late.receiver`,
`initial_set`, `sender_set`, `Late.direct`, `veto` and
`Unmarked.never`. The replay evolves every ordinary tick of a
complete finite cone and checks the stored packets as well as
the detector. The Lean theorems cover the infinite future.

```sh
python -m research forward_loom_forge 01010
python -m research forward_loom_forge 01010 --drop 1
python -m research forward_loom_forge 01010 --drop 1 --direct
```
