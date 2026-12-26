# One binary address, two independent tables and a physical sum

A compact input gives a table and an address. A physical counter
reaches zero at a time determined by the address. That selects a bit
from the table and feeds the bit to the next gate. With two tables,
the machine selects an entry of each, computes their sum and NOR,
then continues at the next address. All sites below belong to the same ordinary Rule 30
orbit. Neither the counter nor the table needs input from a reader.

## Where the address goes

Use the [nested word code](SUCCINCT.md) for each table. A single
enable bit comes first, followed by the one or two table codes, then
the address in ordinary high-first binary with leading zeros allowed.
A machine fixes its number of tables in advance. For an n-bit address
the total length is 1+n plus the lengths of the table codes. A lookup
beyond the end of a table returns zero.

From right to left, a digit at position j supplies 2^j copies of itself.
Lay the blocks in high-first order. Call the resulting word w. Its
length N is 2^n−1, regardless of the digits. Its number of ones is the
numeric address A. [Lean verifies both identities](../../../Rule30/SuccinctBalanceIndex.lean).
A literal implementation of w as a nested word needs n²+12n+5 code
bits. The [loader](../../../Rule30/SuccinctBalanceLoader.lean) constructs
that word from the n address bits. It does not receive A as an
additional parameter.

For each table, put 26N zero entries before its data. The operand
slots on the other side of the row are given below. A table with one
column uses the two successive charges a and NOT a per entry. A
two-column table uses a, c, NOT a, NOT c. Each record has fixed total
charge independent of its contents.

| Quantity | One table | Two tables |
| --- | --- | --- |
| Initial high slots | 42N | 84N |
| Copies of w | 133 | 266 |
| Final zero slots | 28N | 56N |
| Cells per slot | 715 | 715 |
| Cells per western entry | 14,666 | 29,332 |
| Periods of western and eastern backgrounds | 425,314 and 35 | 850,628 and 35 |
| First report time t when enabled | 1025 + 14666(26N+A) | 1025 + 29332(26N+A) |

The initial eastern fields are given by [one slot lookup](../../../Rule30/SuccinctBalanceEast.lean)
and a phase modulo 29. [The western lookup](../../../Rule30/SuccinctBalanceDouble.lean)
at position −2−j uses the record with index j divided by the record
width, rounded down. Its phase uses j modulo the corresponding
western period. This is a constant table for each possible record.
Round the number of records up to a multiple of 29 and use the fixed
zero-record period beyond. The [finite seed theorem](../../../Rule30/SuccinctBalanceDoubleSeed.lean)
proves the result site for site. The initializer needs the lengths and
the individual input bits. It never counts the ones, selects a winner
or runs a search for a successful launch.

## What happens on the orbit

The first stationary report is the word `010111000011` at −480
through −469. Disabling the machine changes one site in the header
and prevents this report forever. Enabling it signals the start of
the selected operation for **either** result. The proof checks every
tick before the report.

For the [one-table version](../../../Rule30/SuccinctBalanceRead.lean)
the entry at A appears at −1556 at t+3310. The corresponding count
is zero or one, and its complement appears at −2412 at t+5390 and
−3499 at t+8700. These are physical cells. The tested operation is
fixed. For any other compact operand w the same retrieval uses its
population count directly.

For two tables let j start at zero and put s = t+21618j. Let r be
NOR of the two bits at A+j. The [stream theorem](../../../Rule30/SuccinctBalanceStream.lean)
gives all three observations for every j.

| Tick | Site | Physical result |
| --- | --- | --- |
| s+8127 | −3309−7714j | r |
| s+10780 | −4355−7714j | r |
| s+14090 | −5442−7714j | r |

When r is one, a fresh twelve-site word ending at the middle site
first appears there at the indicated tick. When r is zero, that
tick has no match. The [receiver proof](../../../Rule30/SuccinctBalanceDoubleEnd.lean)
leaves subsequent wake hits on a negative outcome unspecified. A
different receiver is used at each j. The fixed first report and
these later signals serve different purposes. See the
[underlying paired-charge construction](../lamp_stop/CARRIER29_RIM_DUET_BALANCE.md)
for entry, arithmetic and causal checks.

## A sum without a supplied clock

Fix the record number j before choosing either table or the address.
Monitor the same word `010111000011` at three stationary twelve-cell
intervals, starting at −4366−7714j, −4337−7714j and −4308−7714j.
Use the index of the first interval to match as the answer.
[The sum theorem](../../../Rule30/SuccinctBalanceSum.lean) proves
that the answer on the enabled board is the sum m of the two bits
at address A+j. The first match is unique. The disabled board
remains silent on all three intervals for all time.

With N = 2ⁿ−1 the first match occurs at

    11805 + 29332 (26 N + A) + 21618 j + 29 m.

The formula is a conclusion. Neither the initial detector at −480
nor a predicted duration is needed to read this race. A single
stationary observation area suffices at j = 0. Watching all j
requires different areas.

The proof [protects all three intervals](../../../Rule30/SuccinctBalanceShield.lean)
across the initial countdown, earlier records and the two additions.
Subtracting a possible sum from the actual sum leaves five relative
positions. The [strip checker](../../../Rule30/SuccinctBalanceLane.lean)
and [gate calculation](../../../Rule30/SuccinctBalanceRace.lean)
follow all five tracks through the final contact.
[Uniqueness](../../../Rule30/SuccinctBalanceContact.lean) excludes
any match at the wrong interval through the tick of the true hit.
It gives no restriction on later matches. The spacing matters.
For two zero bits at address zero with an empty address string,
an AVX scan of *every* start in that area can find a match 55 sites
right of the first interval, 144 ticks too soon.

The word is a local physical signal. Interpreting which of three
locations fired gives an external readout of the sum. The orbit
continues, and this signal does not by itself indicate a halt.

## Reusing the selected bits

On the ordinary two-table board write p, q for the selected bits,
X = −4355−7714j and R for the time of the first of the three reports.
At R, [sixteen physical cells](../../../Rule30/SuccinctBalanceGate.lean)
give all Boolean functions of p and q. For truth tables in binary
order, with the most significant digit corresponding to 00, the
distances west of X are

    2  5  1424  1379  1383  1376  14  3  0  10  1392  1390  1382  1377  1  7

The time R can depend on the data. [Subsequent updates](../../../Rule30/SuccinctBalanceConsume.lean)
combine the neighboring XOR and AND into OR at X−367 at R+1.
A separate triple of cells produces XOR at X−1488 at R+2, and
another produces NOR at X−1809 at R+3.

There is also a [common time](../../../Rule30/SuccinctBalanceHalf.lean)
independent of p and q. At t+21618j+10783 the four cells from X+47
through X+50 contain zero, XOR, AND and NOR in that order. One more
tick gives OR at X+48. These facts hold at every record on the same
trajectory. Both results use ordinary Rule 30 updates.

## Adding an independent carry at one designated record

A [separate installation](../../../Rule30/SuccinctBalanceAdder.lean)
puts a bit c and the self-delimiting record number j before the two
table codes and the address. Their combined overhead is
2 floor(log₂(max(1,j)))+4 bits. Both backgrounds are unchanged.
Let K = 26N+A, n = 16098+29332(K+j), V = 11762+29332K+21618j.
Only the two initial sites −n−7 and −n−6 may differ from the ordinary
two-table board. A [phase calculation](../../../Rule30/SuccinctBalancePins.lean)
uses c and V modulo 29. Neither replacement depends on any table
entry. This loader uses the numeric address to position its carry
input. It leaves the original physical lookup and first report intact.

At t+21618j+10775, [the pair](../../../Rule30/SuccinctBalanceOperand.lean)
with low digit at −4304−7714j and high digit one site west reads p+q+c.
This includes j beyond the table ends. More generally, the same two
sites at launch can supply any residue modulo four to add to p+q.

The additional input has a cost. Changing the two sites can destroy
the quiet phase needed for later visits. In particular, with both
tables equal to 001 and an empty address, setting c=0 for j=0 leaves
no match at any of the three expected times and places for record 1
in both native runners. The one-addition theorem makes no assertion
about later records on the changed board. The original stream theorem
still applies to the original board.

## Scope

There is no finite horizon in the stream theorem. Once the finite
tables end, the inputs to the NOR are fixed zeros. The read position
advances by one, independent of the previous result. This still lacks
a writable program or a way to select the next address from the
computed value. The physical lengths and times grow exponentially in
the address width. A universal interpreter and a new hardness bound
for explicit prediction would each require further work.

## Reproduction

~~~sh
make orbit_fast
lake build Rule30.SuccinctBalanceAdder
python -m unittest tests.python.general.test_complexity_charge
~~~

The [program](charge.py) provides direct raw cell queries, literal
installation and AVX replays. With tables 11000 and 00010 and binary
address 1, both AVX-512 and AVX2 found the first report at 792,989
and read 0, 1, 0, 1 at all three successive sites for each of four
visits. The separate large-index test checks addressing without
expanding the 155-bit address into physical slots.


For a timing-independent test use `Machine((Lit("0011"), Lit("0110")), "").race(j)`.
Both AVX-512 and AVX2 found sums 0, 1, 2, 1, 0 at ticks 11,805,
33,452, 55,099, 76,688 and 98,277. The last read falls beyond the
end of both tables. The finite test bound uses only j and the
address width. Each replay starts from the same row, with no edits.


The methods `gates` and `half` replay the unmodified two-table board.
`Addition(machine, j, c).replay()` uses the two extra input cells.
AVX-512 and AVX2 agreed on all eight triples of inputs, and on both
extra carry values at address 0 and 1 in the tables 01 and 11. The
two first reports for the one-digit addresses were at 763,657 and
792,989 ticks.
