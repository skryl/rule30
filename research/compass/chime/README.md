# Physical signals set the next command time

Two arbitrary words X and Y and a saved payload run in one finite
Rule 30 patch on blank tails. A two-cell moving scan finds the first
address. Three more raw cell readings select the return date. Restart
the same test at that date. **The observer never decodes the rank**
or takes a list of future command dates.

A written bit can change a later choice at the same address. Compare
two ordinary runs that differ in only one logical word. They have the
same command dates up to the choice. At that point one run changes X
and the other changes Y. A separate one-cell intervention on a
completed gate output in the first run reproduces the second choice.
The number of intervening commands has no upper bound.

These are observations in moving coordinates. The test gives the
exact return time on every command. It does not inhibit the Rule 30
updates between observations. The operation is still the particular
[two-record transition](../turn/README.md). A programmable instruction
pointer and a fixed stationary halting test remain open.

## Two inputs, one changed operation

```sh
make orbit_fast
python3 -m research compass_chime 2 0 --steps 7
python3 -m research compass_chime 2 12 --steps 7
python3 -m research compass_chime --compare 3
python3 -m research compass_chime --near 2 --data 0
python3 -m unittest tests.python.compass.test_compass_chime
lake build Rule30.CompassChimeEncoding
```

| Tick | First X,Y | Second X,Y | Address | First gate | Second gate |
| ---: | --- | --- | ---: | --- | --- |
| 0 | 2,0 | 2,12 | 3 | 0→1 | 1→0 |
| 57,888 | 6,0 | 6,12 | 0 | 1→0 | 1→0 |
| 62,080 | 6,1 | 6,13 | 2 | 1→1 | 1→1 |
| 66,208 | 4,1 | 4,13 | 0 | 0→0 | 0→0 |
| 67,264 | 5,1 | 5,13 | 1 | 0→0 | 0→0 |
| 69,344 | 5,0 | 5,12 | 0 | 0→0 | 0→0 |
| 70,400 | 4,0 | 4,12 | 5 | 0→1 | 1→1 |

Both first commands write X = 6. Five more commands finish at the
same dates. At 70,400 both scans stop at address 5. The bit from the
first gate returns as the enabling cell for this decision.

* In the first run the cell is one. The command sets bit 3 of X.
  At 367,392 the pair is 12,0.
* In the second run the cell is zero. The command clears bit 2 of Y.
  At 103,200 the pair is 4,8.

Now start at 2,0 again. In the comparison, change **only site 2,051
immediately after tick 2,080**, when the first gate has written its one.
All earlier tests of the first command are complete. The five intervening
return dates are unchanged. This time the enable is zero at the later
decision and the return is at 103,200. The intervening dates and choice
match the second run. The two compared rows can differ elsewhere. No
logical decoding of the edited future is assumed.

The fourth example tests a different path. A late zero at tick 3,712,
site 3,688, has already been used. Complementing it in a comparison
preserves three intervening commands' dates. At tick 8,320 the ordinary
scan stops at 6 and the altered scan stops at 3. Their next returns
are 667,808 and 16,544. In the general theorem the changed command
takes less than an eighth as long.

## Recognizing a command without its input values

The records are X₀,Y₀,X₁,Y₁,… with low bits first. A rank n has
reflected binary Gray code equal to the interleaving of X and Y.
At the first zero bit j of n, the command tests the two records at
j and j+1. If both are zero the second becomes one. Otherwise the
first toggles. Every other record and the payload survive.

In the right-moving frame ray r means physical site r+t at elapsed
tick t. The source is at ray −2. Follow its head moving to the left.
At positive local tick t the two sites are −2−t and −3−t. Test the
first for zero, then the second for one. At tick zero only the
second test is used. The first successful test fixes the distance
to the stopping ray. Recover j by looking up this distance in the
strictly increasing table of header taps. This is the same
[head scan](../../watch_head/contact/README.md) at every entry.

Let L = 2^j. Time units below are P ordinary ticks, where
P = 16 · 2^max(1,k) for a k-bit payload. The recorded distance and
ray table come from that header, recoverable from the current row.

1. At L units read the latch on tap j+1. It is the complement of
   the old record j. At 29L units it has that value again.
2. Sample tap j+3 twice at two fixed offsets before the short
   candidate. Its change is the joint-zero gate. The readings begin
   after 6L and end by 29L. The [four-phase calibration](../turn/README.md)
   selects those offsets using the header and j only.
3. Take the long arm if the latch is high and the gate changed.
   The latch guard is redundant on valid inputs. It still has a
   well-defined effect on altered rows. The short candidate is
   1+32L. The long candidate is 1+(130+32j)L. On an ordinary long
   command the same two offsets before the second candidate give
   equal readings.

At any elapsed time t the event predicate uses the scan only through
t. It waits until the first candidate is due before consulting the
other measurements. There is exactly one event. The next operation
takes its own measurements from the resulting row. With the empty
payload this is one fixed procedure for all input pairs.

Each command has a physical XOR on its first receiver. The result,
up to the address's fixed polarity, agrees with the latch. On the
long arm it arrives at the second receiver's selector at a launch
(33+16j)L units into the command. This time the opposite record
keeps the write and the first record is restored in the decoded
registers.

## Installation and timing proof

For a positive integer r let λ(r) be the highest power of two
dividing r. Use the phase

```text
H(n) = n + 1 + 32 · sum of λ(r) over 1 ≤ r ≤ n.
```

Place a one on either side of the saved word starting at site zero.
Advance this finite seed in the moving frame for P·H(n)+1 ticks to
compile the input. The patch starts at −2(P·H(n)+1) and ends at k+1.
Only ordinary Rule 30 acts subsequently.

The sum S in H satisfies S(2u) = u+2S(u) and S(2u+1) = u+1+2S(u).
When n+1 is L times an odd number these give H(n) = n+1 modulo
16L. The low phase therefore supports the scan and both gate inputs.
The short arm advances n by one. On the long arm the records were
both zero and the rank advances by 1+2L. Taking the corresponding
differences of H gives the two durations above. The events are
verified against those differences. No value of H enters the
observer.

For every j there is an ordinary pair of inputs at ranks L−1 and
25L−1. Only records j+2 and j+4 differ, both in the same word.
At the common later command the ranks are 4L−1 and 28L−1. The scan
stops at j+2 in each. The second operand is zero in both, and the
first operands differ. There are at least j/2 intervening commands.
Their active addresses are below j. They cannot see the earlier
changed tap, so even the one-cell comparison has the same return
dates through the launch of this later command.

Every installed orbit encounters arbitrarily large j with the first
of these comparisons available. It also encounters the late-zero
comparison at rank 15L−1. In that case the changed tap is closer.
The last intervening test that could look past it has a low, unchanged
latch and cannot take the long arm. The next scan at 16L−1 changes
from j+4 to j+1. These statements about alternate rows are separate
from the ordinary whole-row invariant.

## Verification

The Lean namespace is `Rule30.Rotor.Front.Pair.Compass.Chime`.

| Modules | Selected results |
| --- | --- |
| [Sum](../../../Rule30/CompassChimeSum.lean), [Time](../../../Rule30/CompassChimeTime.lean), [Sync](../../../Rule30/CompassChimeSync.lean) | `block`, `advance`, `Panel.sync` |
| [Scan](../../../Rule30/CompassChimeScan.lean), [Gate](../../../Rule30/CompassChimeGate.lean), [Latch](../../../Rule30/CompassChimeLatch.lean), [Event](../../../Rule30/CompassChimeEvent.lean) | `Panel.stop`, `window`, `gate`, `tentative`, `exactEvent`, `alarm` |
| [Protect](../../../Rule30/CompassChimeProtect.lean), [Earlier](../../../Rule30/CompassChimeEarlier.lean), [Track](../../../Rule30/CompassChimeTrack.lean), [Compare](../../../Rule30/CompassChimeCompare.lean), [Distance](../../../Rule30/CompassChimeDistance.lean) | `Panel.preserve`, `earlier`, `exactReturns`, `changed`, `remote` |
| [Write](../../../Rule30/CompassChimeWrite.lean), [Transfer](../../../Rule30/CompassChimeTransfer.lean), [Choice](../../../Rule30/CompassChimeChoice.lean), [Steer](../../../Rule30/CompassChimeSteer.lean) | `Panel.writeFirst`, `writeSecond`, `driven`, `forced`, `feedback` |
| [Twin](../../../Rule30/CompassChimeTwin.lean), [Pair](../../../Rule30/CompassChimePair.lean) | `differences`, `oneWord`, `alternate`, `Panel.paired`, `synchronous` |
| [Header](../../../Rule30/CompassChimeHeader.lean), [Read](../../../Rule30/CompassChimeRead.lean), [Encoding](../../../Rule30/CompassChimeEncoding.lean) | `recognizes`, `read`, `prepare`, `loop`, `fixed` |

The [replay](compass_chime.py) obtains every date from the observed
signals before checking the logical arithmetic. It keeps an exact
suffix in ray coordinates and widens it on demand. A separate native
replay checks every sampled site. The [tests](../../../tests/python/compass/test_compass_chime.py)
include whole patch transitions and the comparisons. With payload
`0` and both words initially zero, a 64-command AVX-512 check
observed 19 long arms through address 8 and reached tick 4,395,712.
These finite checks supplement the proofs.
