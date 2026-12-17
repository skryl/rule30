# A smaller scheduled counter exit with synchronized branches

The five binary appendants remain `10000,00100,01000,0,00110`.
Run the [counter](../counter/README.md) through any positive
number R of four-sweep rounds. The high bit at the last generated
reading selects either of two arbitrary continuation states.
**Both paths arrive at the same sweep number.** Their command counts
can differ once they enter the decoder.

One initial frame encodes 01 or 11. The suffix is identical on the two
inputs. All four readings in each round use generated data. Only the
last reading has the altered phase. This is a scheduled exit, and its
timing words are consumed in the process.

## One-round replay

Choose destination tape `10000` on low and the empty tape on high.
One repeats forever and the other genuinely exhausts. The
[earlier implementation](../exit/README.md) required
30,599,195,803,498,860,358,876,653,125,318,362,346,134 binary cells.
The new installation takes **286,026,159 cells**. Its final high
command is 1,289,605,018 on both inputs, counting from zero.

| Input | Generated readings | Five decoder phases | Cleanup sweeps | Destination |
|:---:|:---|:---:|---:|:---|
| 01 | 01 10 11 00 | 11343 | 84 | 10000 |
| 11 | 11 00 01 10 | 22120 | 84 | empty |

These lengths are examples, with no minimality claim.

## Construction

[Recover](../recover/README.md) compiles a suffix with a
prescribed entering history and exit history. The clock sees
`0420` repeated R times followed by `1`. Its exits are the same list
without the first zero and with a final four appended. Its surviving
descendants are the entire decoder. [Coda.runs](../../../Rule30/ForwardLoomBobbinCodaSchedule.lean)
proves the raw queue and the exact command dates up to the final
reading. [Coda.count and Coda.decision](../../../Rule30/ForwardLoomBobbinCoda.lean)
give the ordinary and altered data heads.

The [ten decoder packets](../../../Rule30/ForwardLoomBobbinExitPath.lean)
select one of two suffixes at the end of the five decoder sweeps.
Each selected suffix clears the corresponding remainder and delivers
its requested state. The two cleanup histories can be padded to a
common length m. The arrival sweep on either branch is 4R+5+m.

For targets having H high bits altogether,
[Coda.length](../../../Rule30/ForwardLoomBobbinCoda.lean) bounds the initial
binary size by

    15320 + 300 (2R+1)³ + 204000 ceil(m/2)³ + 8500 H

The cleanup histories depend only on the two fixed remainders.
[Coda.synchronized](../../../Rule30/ForwardLoomBobbinCoda.lean) supplies a
common schedule at every m beyond the larger of the two general
reset thresholds. [Coda.dispatch](../../../Rule30/ForwardLoomBobbinCoda.lean)
also accepts any shorter pair of verified erasing histories.

## Checking the example

The [replay](forward_loom_bobbin_coda.py) uses two concrete erasing
histories of 78 and 84 sweeps. It verifies both directly on the
actual remainders, padding the first with six additional sweeps.
A beam search retaining up to 128 distinct candidate words per
depth found these histories.

The replay evolves the raw counter frame and both timing words.
For the large decoder it checks all twenty path and packet cases,
then counts the adjacent pairs in the combined packet banks.
Each initial run of padding ones in a passive payload depends only
on adjacent target digits, except for the two endpoints. Each
marker gains the same number of extra ones while waiting. On the
last sweep the ones have become shifts with binary length one.
These counts give all intermediate raw lengths without expanding
the 286-million-cell tape. The tests compare the calculation to
literal programs on small histories. The optional verification
also evolves both complete cleanup suffixes sweep by sweep.

```sh
python3 -m research forward_loom_bobbin_coda 1 --verify
python3 -m research forward_loom_bobbin_coda 3 '' 10000
python3 -m unittest discover -s tests -p test_forward_loom_bobbin_coda.py
lake build Rule30.ForwardLoomBobbinCoda
```
