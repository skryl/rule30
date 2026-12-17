# A fixed alarm after arbitrarily many nonempty appends

Use the three cyclic instructions **1, 0, 0** and mark a one read
by instruction 1, numbering from zero. Watch
**111100010111010101001000000 at sites 7 through 33 on every tick**
from installation. The alarm uses no clock, moving reader or edits.

For each n ≥ 0 there are two covered tapes of length 2n+1.
Both execute 3n unmarked commands, including n nonempty appends.
The remaining tape is a single bit b at phase zero.

* On b = 1 the next command writes one. This new symbol causes
  the first mark at step 3n+1. The first alarm is at tick
  **48n + 3,036**.
* On b = 0 the tape drains. The alarm stays silent forever.
* In a separate diagnostic on the first branch, changing only
  the newly written cell at site 242 at tick 48n + 196
  prevents every later alarm. No earlier alarm occurred.

The time to the first mark and the number of prior writes both
grow without bound. **The prefix is prepared.** Its duration is
known from the input length, and a single input bit determines
which singleton survives. The argument covers this substitution
language. It does not route an unknown first mark of a general
cyclic tag program.

## Substitution and exact return

Write G(1) = 100 and G(0) = 001. Three commands starting on G(b)
consume the group and append b after the entire surviving queue.
The middle command sees zero. If b is one, the append occurs at
the first command. Otherwise the third command appends zero.

Let W(0,b) be b. If W(n,b) ends in d, form W(n+1,b) by removing
that d and prepending G(d). Thus three commands take W(n+1,b) to
W(n,b). In the Rule 30 installation the **entire row** after
48 ticks is exactly the installation of W(n,b), including its
exteriors. This equality requires no translation or reinitialization.

In particular, replacing every bit in W(n,b) by its group in order
gives W(3n+1,b). Running the resulting row for 48 times the length
of W(n,b) generates that entire tape, one nonempty write per bit,
and recovers its entire physical installation. This can repeat
for arbitrarily many generations. For instance,

```
100001001  →  100  →  1  →  generated 1 marked
001001100  →  001  →  0  →  empty
```

The first two arrows take nine and three commands respectively.
Here n = 4, the first mark on the upper input is at step 13,
and the first stationary report is at tick 3,228.

## Physical representation

Compute n by halving the length and rounding down. Set i(0) = 0.
Set i(j+1) = 0 when i(j) = 2j, and i(j+1) = i(j)+3 otherwise.
Site i(n) of the tape, counting from zero, contains b. These are
the only input quantities used to build a row. The replay also
checks membership in the specified family. Without this restriction,
010 and 001 produce identical rows, yet 010 is marked at step one
and 001 never marks. The proof includes this counterexample.

The destination has the [Sieve receiver and spacer](../sieve_driven/README.md)
at sites 1 through 45, the [four-tick Queue](../../compass_queue/fast/README.md)
from tap 4 at site 46, a 155-cell periodic left exterior and a
blank right exterior. Its three-instruction header packs as 215.
At site 46 the packed upper word is 0x2A1D8 for one and 0x2A175
for zero. The effective inputs from moving ray 60 to every lower
ray agree with those of the two-instruction experiment for all
time. The equality persists after a common write-site edit.

Prepare 48n predecessors of that destination, solving each row
from the blank right by

```
x[i−1] = y[i] XOR (x[i] OR x[i+1]).
```

Every two inverse ticks shift the certified left exterior by
31 sites. The resulting patch begins at 1−744n, has 63+696n
cells and ends at 63−48n. While the prefix unfolds, each pop
takes sixteen ticks. At a prefix command boundary the position
r of the last one gives the remaining count (63−r)/16. The bit
at r−10 is b. Together these recover the current source state
including the surviving tape. The observer can require an
unbounded search. The prefix stores its queue in this compressed
form. The individual prefix appends have no separate moving
Queue tap certificates.

At tick 48n the four-tick Queue takes over. Its header, tap 4
and command are verified on that same unedited orbit. The newly
generated one on the upper branch has the independent physical
write-site test described above.

## Rejecting false contacts

Before the Queue launch, site 27 is still blank except possibly
on the final 36 ticks. A finite inverse calculation rules out
the alarm on those ticks too. The five-bit contact 10100 at
sites 22 through 26 occurs during the prepared prefix exactly
when b is zero, n is positive and two ticks remain. It never
qualifies. Both histories reject the raw contacts 16 and 18 ticks
after launch. The one branch rejects two more 2,756 and 2,758
ticks after launch.

## Verification

```sh
lake build Rule30.WatchHeadSieveAppends
make orbit_fast
python3 -m research watch_head_sieve_blocks --blocks 4 --diagnostic
python3 -m unittest discover -s tests -p test_watch_head_sieve_blocks.py -v
```

The replay checks finite cones. Kernel results are in
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks`.

| Result | Lean modules |
| --- | --- |
| Source triples, literal and substitution | [Blocks](../../../Rule30/WatchHeadSieveBlocks.lean), [Wire](../../../Rule30/WatchHeadSieveWire.lean) |
| Moving Queue, all-time header comparison and sender suppression | [Terminal](../../../Rule30/WatchHeadSieveTerminal.lean), [Hear](../../../Rule30/WatchHeadSieveHear.lean) |
| Inverse preparation, state recovery and continuous guard | [Rewind](../../../Rule30/WatchHeadSieveRewind.lean), [Rear](../../../Rule30/WatchHeadSieveRear.lean), [Before](../../../Rule30/WatchHeadSieveBefore.lean) |
| Finite encoding, simulation, whole-row generation and append count | [Install](../../../Rule30/WatchHeadSieveInstall.lean), [Substitution](../../../Rule30/WatchHeadSieveSubstitution.lean), [Appends](../../../Rule30/WatchHeadSieveAppends.lean) |
