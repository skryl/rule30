# Following the last marker indefinitely

Trill uses the fixed Coda encoding with margin 1. Both exteriors are
independent of the tape. The initial patch never changes. The stationary
Queue reads turns 0 through 6m+1, where m counts Duet digit pairs. A moving
reader picks up turn 6m+2 and all later turns. It reads the same physical
orbit. Each reading gives both live tag heads, the one or three tick
delay selected by the first head, and the mark of the second head.

The moving reader has its own raw code. Its launches do not certify
the full stationary Queue windows. It follows a returning bit and
a periodic pattern of generated letters. It does not model the full
growing tape cell by cell.

## Finding the transfer

At site −8720 compare each bit at tick b with the bit at b+303.
Call a difference a break. Take a break followed by 149221 ticks
with no further break. If b−3 was also a break, start the moving
reader at b+168036. Otherwise start at b+167995. The last sample needed
for this decision precedes startup by at least the distance to the new
site, 16801. This is a rule for observing the orbit. No message is
inserted into Rule 30.

Every stationary turn includes a break. After the final return only the
terminal pattern can produce breaks. The two possible last breaks occur
at offsets 7 and 48 from the return. The test distinguishes them and
therefore supplies exactly one start time for every tape, without a
length, launch phase or turn count.

## Moving reader

Begin at site 8081. While resting at site x, read sites x minus
1, 3, 5, 6, 8 in that order. A word 00000, 11101 or 11110 launches a
pair. Read a at x. Wait d ticks, one if a is high and three if low.
Read b at x−4+d and the mark at x−10+d. The mark is exactly a AND b.

Independently, the word 1100 at sites x minus 0, 1, 2, 5 starts three
steps to the right at one site per tick. Resume scanning on arrival.
The proof gives exactly three launches in each 30 ticks at offsets
4, 11 and 15. The advancing marker carries the outgoing selector s.
The observed selectors are s, its complement, its complement. The
second readings are 010. At the middle launch of triple k, counted
from zero, the source tape has length 64(k+2).

## Interventions

Flipping either stationary tap before the last turn changes every
moving selector and wait. Flipping both cancels. The transfer time
and all moving launch times agree across the four trials.

At any moving high-high launch, flip either or both taps after reading.
Four ticks after launch the next header still fires. Its raw selector
is the XNOR of the edited taps. Either single edit turns the wait
from one tick to three and the next operand and mark are both low.
This local experiment verifies the next launch. It makes no claim
of indefinite recovery after a moving tap edit.

The main theorems are Trill.live, Trill.growth, Trill.feedback and
Trill.intervention. Run
`python -m research compass_bell_crest_tempo_field_carry_trill 0001`
or `python -m research compass_bell_crest_tempo_field_carry_trill '' --edit 0 1 0 --full`.
The replay checks all four moving interventions on the actual
27-cell neighborhood of each high-high launch.
