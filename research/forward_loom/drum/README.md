# A stationary alarm from the length of a generated queue

Watch **site 0 at every tick** for the nine bits `001000101` in
time order. On the inputs below they appear exactly when the source
eventually halts, with the first copy ending 32 ticks after its first
empty state. There is no supplied deadline. A second detector reads
sites 8 through 20 for the simultaneous word `0110110111100`. Its
first occurrence is on the empty step itself.

The quiet site follows a 1,401-tick rhythm. The last blank record
moves a physical mark onto site 20, where an expected high is
missing. Thirty-two ticks later site 0 is high instead of low.
In a separate diagnostic run, restoring just that one high at
site 20 keeps site 0 on its clock through the scheduled response.
The proof makes no prediction about that edited run later.

This is a direct encoding of one restricted 20-slot cyclic tag
program. The two independent header bits decide whether the
source stops. The entire payload can affect how many blanks are
generated and hence the physical time of exhaustion. This route
uses the [Weave carrier](../weave/README.md) independently of
the Queue Fast parser. It does not establish universality or an
alarm for arbitrary cyclic tag inputs.

## The two source sweeps

Write e(i) for 20 bits with a single one at zero-based position i.
Let Z(k) denote k records of twenty zeros each. The raw tape has one
header and n payload frames. The header has bit a at 2, bit b at 3,
a one at 12 and zeros elsewhere. Payload letter c is e(13+c).
The source starts in slot 0. Each command removes one bit, appends
the indicated word only for a one, then advances the slot modulo 20.

| Slot | Appendant |
| --- | --- |
| 0, 12 | e(0) |
| 1, 19 | Z(14) |
| 2 | one zero |
| 3 | nineteen zeros |
| 6 | Z(1) |
| 9, 11 | Z(141) |
| 13 | ones at 5 and 10 in twenty bits |
| 14 | ones at 7 and 10 in twenty bits |
| all others | empty |

The first sweep generates r = a+19b zeros, e(0) and the two-one
tokens for the payload. If a = b, the sentinel e(0) copies, the
other tokens emit nothing and e(0) repeats forever. Otherwise the
next sweep reads the sentinel in slot 1 or 19. Each generated token
writes 141 records for the one at 10. Its other one writes one more
record precisely when c = b.

Write h for the number of payload bits equal to b. For unequal
controls the blank queue has R = 14+141n+h records. The first
empty state is after 40(n+1)+r+20R commands. The installer uses
neither h, R, this command number nor a table of prospective dates.

## Where the records are

The finite patch starts at site 0 and has 5919+52542n bits. Both
fixed tails repeat every 47,634 sites. From east to west install
the following pieces.

* A 651-cell bridge. The a bit selects the field outside one
  socket. The b bit sets that one cell to its complement. Equal
  controls transmit the cold period-34 pair forever. Otherwise
  a pulse carrying b enters the next piece after 227 ticks for
  zero or 219 for one.
* Four N turns per raw payload frame, followed by one NMN.
* One group per payload letter, in order. Write nine copies of
  MNN for zero or nine copies of NMN for one.
* One E, then M repeated indefinitely to the west.

The fields encode the payload once. They continue to evolve under
the idle clock while the front approaches. The first source sweep
is a frame recoding, with the pending payload already represented
by these fields. It does not require unrestricted appends of new
two-one tokens to a general physical queue. The second sweep tests
these generated symbols against the travelling bit. Each match
takes 306 extra ticks at the same ray and therefore adds 306
ordinary sites to the distance still to travel.

After a prefix of generated tokens, let k be the current number
of queued blank records and m the number of tokens left. The
pulse is at the absolute site

    306 k + 51390 m + 1293 − E(b)

where E(0) = 998 and E(1) = 972 are the erase crossing times.
The unconsumed literal groups and the erase field remain below
the pulse. After E, at tick D = 4194+30537n+306h, the pulse is
at site 306R. Each following M crossing takes 1,095 ticks and
moves the pulse 306 sites west. At D+1095j−43, for 1 ≤ j ≤ R,
the source has exactly R−j records left. The same 76-site strip
appears starting at 306(R−j)−43, placing its missing high at
306(R−j)+20. Only j = R puts it at 20.

| First event | Ordinary tick |
| --- | ---: |
| Last blank consumed, mark at 8 through 20 | 19481+184932n+1401h |
| First break and end of the nine-tick word at 0 | 19513+184932n+1401h |

The dates relate true commands to existing rows. They are proof
indices, never instructions to the automaton. Each source command
has positive physical duration. Individual substeps of a frame
use the simulation relation. The distance invariant is proved at
frame boundaries. On the negative branches the entire region
through site 20 keeps its prescribed clock for all time.

## Verification

Import `Rule30.ForwardLoomDrumResult` and open
`Rule30.ForwardLoom.Drum`. The main results are
`Source.simulation`, `Source.init`, `Source.spatial`,
`Source.temporal`, `Source.oscillator` and `Source.first_break`.
Use `Source.progress` and `Source.consume` for the geometric
invariants, `isolated` for changing the header socket and
`Mounted.intervene` for the last-blank edit. `screen_all` checks
the two stationary diagonals against the previous Weave transit
checkpoints. `noNote` and `noSong` check the complete cold cycle.

The replay computes source commands separately and then runs
ordinary Rule 30 on a finite light cone with no intervening writes.
The optional step count only bounds this finite check.

~~~sh
python -m research forward_loom_drum 0 1
python -m research forward_loom_drum 1 1
python -m research forward_loom_drum 1 0 0
python -m research forward_loom_drum 1 0 1
~~~

| a | b | Payload | Source commands | Mark | Site-zero break |
| ---: | ---: | --- | ---: | ---: | ---: |
| 0 | 1 | empty | 339 | 19481 | 19513 |
| 1 | 1 | empty | cycles | never | never |
| 1 | 0 | 0 | 3201 | 205814 | 205846 |
| 1 | 0 | 1 | 3181 | 204413 | 204445 |
