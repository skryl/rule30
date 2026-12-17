# A data-dependent pulse decides when a tag queue runs out

Watch **0010 at sites −3 through 0** on every ordinary Rule 30 tick.
It first appears when site 0 misses a high of the 13-tick clock.
Alternatively watch for **00100 over time at site −11**. That word
first ends nineteen ticks later. Both tests remain silent forever
if the source runs forever.

The source is the twelve-phase [Twins](../twins/README.md)
program on two arbitrary binary fields u and v. Let a and b count
their ones. The program runs out of data exactly when **a ≠ b**.

* For **a ≥ b**, [Ledger.ordered](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerCounts.lean)
  uses one literal 828-cell packet per input bit. At fixed lengths
  the two physical half-rows can be prepared independently. When
  a = b+1, every one in u and every zero in v has a causal test.
  Clearing just its reached high, at its own data-dependent tick,
  prevents both reports forever.
* For **all u and v**, [Ledger.both](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerSquare.lean)
  uses one packet per ordered pair of positions. The installer
  computes a local AND or NAND for each pair. No population count
  or tag simulation is needed.

This is a physical count comparison. The first-pass writer
decisions have individual raw tap sites on the same orbit as the
clock. The later halving passes are proved in the cyclic tag
system. The Rule 30 count pulse uses their arithmetic criterion
and does not display their full queue states. The comparison
deadline depends on field lengths. This leaves general unbounded
cyclic tag halting open.

## The source and its writers

Write U = 100000, D = 001000, E = 000010 and Z = 000000.
A one in phase 2 or 8 writes D, phase 4 writes 0, phase 6
writes U and phase 10 writes E. All other appendants are empty.
Every bit advances the phase. Start in phase zero.

Encode each high data bit by ZU and each low bit by ZZ.
Put ZD after the first field and ZE after the second. The
[first generation](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerSource.lean)
leaves Uᵃ D Uᵇ E at phase zero. Each matching low digit
causes a pass that halves both counts. The first mismatch
produces an extra zero, shifts the later reads to odd phases
and ultimately empties the tape. Equal counts eventually
regenerate DE forever.

Each data slot has a command in phase 6. Numbering from zero,
the commands are 12i+6 for uᵢ and 12(|u|+1+i)+6 for vᵢ.
[The writer proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerWrite.lean)
identifies the exact pending tail and the append decision at
each such command. The tail is common to both choices of the
current head.

## One physical read per input bit

In linear mode the data w are u followed by the complement of v.
Set m = |w| and k = |v|. Let H denote the number of ones in w.
Then H−k = a−b. The condition a ≥ b ensures the pulse cannot
arrive before the comparison. For any separation n ≥ 0 put

~~~text
T = 77 + 714m + 17k
J = 41(T+34+13(n+1)) + 34 − T
L = J + 828m
F = 130T + 6101 + 1677n
~~~

One [828-cell packet](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerSeed.lean)
from the [period-17 carrier](../../hidden_tile/balance/README.md) occupies
the interval [L−828(i+1), L−828i) for datum i. A fixed 234-bit
launch starts at L. The western section uses the same periodic
guide for every word of length m at threshold k. The complete
patch starts at 533(n+1)+1 and has 40T+1661+828m cells between
fixed periods 533 and 1.

Let r count the high data strictly before i. The taps refer
to the evolving physical row.

~~~text
t = 683 + 714i + 17r
p = L − 828i − 705 + t
~~~

At tick t−1 the three cells p−2 through p read 1, ¬wᵢ, 1.
At t site p reads wᵢ. Changing only the middle of the earlier
triple changes **just p** in that entire next row by the
[one-tick relay](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerRelay.lean).
The high tap means a writer in the first field and a skipped
write in the second. The next read lies 714 ticks later on a
low and 731 ticks later on a high.

The high packet reaches a 78-ray middle crossing. At the tap
it has spent 39 ticks there. [Gate](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerGate.lean)
proves that clearing the high finishes the crossing in 12 more
ticks, saving exactly 17. The pulse and the remaining pieces
regain their standard alignment. [Subtract](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerVeto.lean)
tracks the adjusted arrival through the rest of the word.
For H = k+1 this puts the pulse precisely on time. The
[command comparisons](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerRelease.lean)
show that the opposite source head also exchanges exhaustion
for immortality. All interventions are separate diagnostics.

The first departure from the ordinary guide at ray J occurs at
77+714m+17H. Both low rays match the guide until that tick.
At T, physical site J+T reads zero for H = k and one for H > k.
The [Pin](../rivet_pin/README.md) receiver converts
the one to a first missing high at F. No observer queries T, J, p
or any earlier pulse to decide whether the alarm fires.

## Fixed lengths and the two-sided comparison

The [separation proof](../../../Rule30/CompassBellApertureSevenSoundPortRivetLedgerSeparate.lean)
rules out a finite-state scan of the source tapes and even of the
complete physical patches. For any h and M take fields of length
2ʰ M with 2ʰ i leading ones for each i from 0 to M. The fields
can be compared after at least h matching passes. Two different
lower counts i < j are distinguished by one upper count j.
Both pairs respect the order promise and use identical field
lengths, deadline and preparation below the packets.

To drop the promise, form the four rectangular arrays of ordered
pairs uu, uv, uv, vv in that order. Use AND on each same-field
array and NAND on the other two. The resulting data have
m = (|u|+|v|)² and k = 2|u||v|. Then H−k = (a−b)².
This is the quadratic mode. The independent half-row and individual
source-writer results refer to the linear mode.

## Replay

~~~sh
lake build Rule30.CompassBellApertureSevenSoundPortRivetLedgerRelease
make orbit_fast hidden_tile_pin
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_seven_sound_rivet_ledger.py'
python3 -m research compass_bell_aperture_seven_sound_rivet_ledger 11 1
python3 -m research compass_bell_aperture_seven_sound_rivet_ledger 11 1 --clear 1
python3 -m research compass_bell_aperture_seven_sound_rivet_ledger 0 1 --grid
~~~

For 11 and 1 the raw taps are 1, 1, 0 at ticks 683, 1414, 2145.
The first two alarm words occur at 296781 and 296800. Clearing
the second high advances the third tap to 2128 and the pulse
departure from 2253 to 2236. The replay checks every detector tick
through 296800. Permanent silence on that edit is a Lean result.
