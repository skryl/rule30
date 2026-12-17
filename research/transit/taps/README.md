# Three states describe period doubling

Fix a starting value on n cells. Choose an [attainable action](../actions/README.md) uniformly among those of **zero clock residue**, and repeat it. At each width from 1 through n, record a 1 if including the newest cell doubles the first return time, and a 0 otherwise. Start with period one at width zero.

[Lean proves](../../../Rule30/TransitTapLaw.lean) that the **entire string of decisions** has the same distribution as this three-state procedure. Start in Clear and toss one fresh fair coin per cell.

| State | Coin 0 | Coin 1 |
| --- | --- | --- |
| Clear | Write 0 and stay Clear | Write 1 and go to One |
| One | Write 0 and go to Clear | Write 1 and go to Blocked |
| Blocked | Write 0 and go to One | Write 0 and go to One |

The precise count comparison is `Rule30.Controlled.Exact.Lift.law`. It applies to any function of the record, including the indicator of a specified sequence. [Every sequence accepted by the procedure is attainable](../../../Rule30/TransitTapWords.lean), with the initial value prescribed in advance. Thus the forbidden substrings are 111, 11011, 1101011, and in general 11 followed by zero or more copies of 01 followed by 1.

Uniform sampling here means equal weight for each different action table with the indicated clock. The [code enumeration](../../../Rule30/TransitActionCodes.lean) gives each such table exactly once by setting the time bits to zero. A random exterior need not induce this distribution.

## Size of the period

Write Q for the number of ones, so the period in passes is 2^Q. For n positive the sharp largest possible Q is floor((n+2)/2). The [mean bound](../../../Rule30/TransitTapMean.lean) is

    2n ≤ 5 E[Q] ≤ 2n+3.

The calculation assigns credits 3, 2 and 0 to Clear, One and Blocked respectively. If Z is five times the running count plus the current credit, each step increases Z by two in expectation regardless of state. Its conditional variance per step is at most four. The Lean proofs `mean` and `second` give E[Z] = 2n+3 and E[Z²] ≤ (2n+3)² + 4n.

| Width | Mean Q, rounded | Largest Q |
| ---: | ---: | ---: |
| 4 | 1.8125 | 3 |
| 8 | 3.4063 | 5 |
| 16 | 6.6012 | 9 |
| 32 | 13.0000 | 17 |
| 64 | 25.8000 | 33 |
| 128 | 51.4000 | 65 |

[The maximum](../../../Rule30/TransitTapMax.lean) is attained by a single table on every starting value simultaneously. Increment the binary number on cells 0, 1, 3, 5, …, leaving the other cells fixed. The carry into each cell after 1 skips the immediately preceding input, which makes it admissible.

## Why the next bit can be forced

A unitriangular action updates cell j by XOR with a toggle depending on the j earlier cells. The first j cells have a period p. The next decision is the XOR of the toggle over those p different prefix states. A one flips cell j after p passes and therefore doubles the period. See [TransitLift](../../../Rule30/TransitLift.lean) and [TransitLiftSum](../../../Rule30/TransitLiftSum.lean).

At zero clock residue the toggles at different cells have independent codes. An admissible toggle at j ≥ 2 has the form

    arbitrary(first j−1 inputs) XOR
      (input j−1 AND admissible(first j−2 inputs)).

If the last period stayed fixed, the orbit projects injectively even after dropping the last cell. One arbitrary table entry can flip the orbit sum. If the last period doubled, each projected state appears twice with opposite last bits. Only the smaller admissible coefficient survives. If the second-to-last period also doubled, that smaller sum vanishes in pairs. Otherwise we have exactly the same question two cells earlier. Both initial cells allow unrestricted toggles.

[TransitOpportunity](../../../Rule30/TransitOpportunity.lean) proves this recursion. When a flip is available, adding a particular admissible toggle pairs up the codes with opposite decisions. [TransitSamples](../../../Rule30/TransitSamples.lean) verifies that the resulting counts are equal. The three states implement this test using the already written decisions.

## Physical consequence

Place a finite exterior to the right of the strip and let p be a positive time when the exterior returns. Every p ticks the same action applies to the strip. If 2ʰ divides p, the zero-clock restrictions apply through width 2^(h+1). In particular a physical period p that is a power of two enforces the forbidden-substring test and the maximum bound for the next 2p cells. [TransitTapPhysical](../../../Rule30/TransitTapPhysical.lean) proves the repeated action and the first return for these passes. A single freely supplied tick at boundary 01 has nonzero clock at width three and can give 111.

The physical open question can be approached by finding just one doubling for each prescribed initial strip. At each width m and input, seek a returning exterior whose action doubles the period upon adjoining cell m. Taking the required number of full passes returns the entire exterior and the first m cells while flipping the next bit. The theorem `available_physical` shows that this would imply [all finite action coverage](../../general/transitivity/README.md). The statistics of freely controlled tables do not establish this existence claim.

## Replay

    python3 -m research transit_taps
    python3 -m unittest discover -s tests -p test_transit_taps.py

The [tests](../../../tests/python/transit/test_transit_taps.py) check the complete distribution on every starting input through width four, the sharp example through width nine, and the mean bounds at selected widths through 256.

### A comparison with finite physical exteriors

The three-state chain has stationary probabilities 2/5, 2/5 and 1/5, as can be checked by multiplying by its transition matrix. In stationarity the chance of writing 1 is 2/5. Two successive ones require starting at Clear and getting two ones on the coins, an event of probability 1/10.

An optional [C++ enumeration](../../../native/transit_tap_scan.cpp) compares **actual finite exteriors** sampled uniformly among all n-bit strings followed by zeros. For each one find the first return, then ask whether one further cell doubles the period. The last column tests both that extension and the preceding one.

    c++ -std=c++17 -O3 native/transit_tap_scan.cpp -o transit_tap_scan
    ./transit_tap_scan 26

| n | Exterior count | Doublings | Fraction | Two successive doublings |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 64 | 37 | 0.5781250 | 0.1875000 |
| 12 | 4,096 | 1,641 | 0.4006348 | 0.1181641 |
| 24 | 16,777,216 | 6,710,129 | 0.3999549 | 0.0987561 |
| 26 | 67,108,864 | 26,803,677 | 0.3994059 | 0.1048102 |

These finite numbers are separate from Lean. Convergence for physical exteriors remains unproved. Even agreement of these two frequencies would leave the question of which initial patterns can precede a doubling.
