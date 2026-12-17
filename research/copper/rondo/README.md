# A three-pulse test for the Script interpreter

Three consecutive high pulses from the genuine moving Queue reader
suffice to certify a terminal return on the fixed eight-rule
[Script interpreter](../../../Rule30/DoubleRelayBobbinTrackLatchScript.lean).
The receiver uses two intervals. It needs no command numbers, low
pulses, tape lengths or phase labels.

| Which high times are supplied | First interval | Second interval | Certified commands |
|---|---|---|---|
| Raw sample times | 4 mod 7 | 3 mod 35 | j, j+10, j+20 starting in phase zero |
| Command launch times | 3 mod 35 | 32 mod 35 | j, j+14, j+20 starting in phase four |

The first pulse is already a real terminal half-cycle. The two
later pulses certify it. A receiver can start on any high pulse and
remember just whether the previous interval passed its first test,
plus the current interval counter modulo 35. Every positive
execution eventually reports once every four high pulses. A negative
execution never reports.

## Why the second modulus helps

The [existing seven-residue proof](../../../Rule30/DoubleRelayBobbinTrackLatchBellGap.lean)
gives an interval formula in terms of the earlier phase and
the number of intervening commands. The actual length of the queue
also drops out modulo five. The right edge in symbol coordinates
stays divisible by four. Since 8⁴ is one modulo five, the corresponding
power of eight in the append cost always contributes a factor of one.
The base clock period is also one modulo five.

For adjacent high commands i and j, let A be the earlier appendant's
base-eight Queue value. The [sample interval](../../../Rule30/CopperRondoGap.lean)
is congruent to 2·8ʲ + 8ⁱ + A modulo five. The
[launch interval](../../../Rule30/CopperRondoObserve.lean) is congruent to
4·8ʲ + 4·8ⁱ + A. A [finite check](../../../Rule30/CopperRondoClassify.lean)
of eight phases and nine possible spacings uses both moduli and
allows every possible residue of the long appendant modulo five.
The only surviving pairs have the exact spacings in the table.
[Minuet](../minuet/README.md) then forces the singleton return.

## Scope and checks

`Rule30.Copper.Rondo.match_pair` proves the exact equivalence at
every high index. [The main results](../../../Rule30/CopperRondoResult.lean)
cover every finite two-counter program, including a reader restarted
at any command. In the compiled Mirror subfamily, every qualifying
index can supply a real sender on its own scheduled installation.

These are external high times. The test requires **consecutive**
high pulses with unchanged spacing. The proof does not supply a
physical source of pulses at a fixed site. It gives no guarantee
after arbitrary high-pulse erasure.

`lake build Rule30.CopperRondoResult` checks the proofs.
`python3 -m unittest discover -s tests -p test_copper_rondo.py`
compares both interval tests against literal source states on 248
small examples with the required payload residue modulo seven.
