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
lake build Rule30.SuccinctBalanceSum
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
