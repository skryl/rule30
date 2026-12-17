# One stationary program and every moving command on one row

A three-state rotation at a stationary site supplies a clock for the full moving binary Queue. The construction works with **any finite measured prefix** of the [Carillon listener](../carillon/README.md). Both computations continue on the same ordinary Rule 30 orbit. There is still a gap between sharing the orbit and communicating the answers.

## Why rotation supplies all ranks

The stationary program restores three pins at sites 0, 1 and 2 every 13,270 ticks. After its finite prefix, the western program repeats with one table that cycles the return codes through `000`, `001`, `010`. Every incoming code enters this rotation. All three are silent on the listener.

Write y for the configuration after the prefix, and put q = 13,270 × 2ʲ. At q the entire half-line west of site zero agrees with y. The pins at q and 2q differ because three does not divide 2ʲ.

Suppose the frame moving right one site per tick returned after 2ʲ ticks on all rays from −2q eastward. It would also return after q and 2q. For each pin i, its value at q would be y(i−q), and at 2q it would be y(i−2q). But i−q is in the restored western half. Its value at q equals both y(i−q) and y(i−2q), a contradiction.

[Front](../../../Rule30/CopperCodaFront.lean) turns this argument into an explicit finite bound on finding a changed ray at **every** dyadic offset. [Rotor](../../../Rule30/CopperCodaRotor.lean) works for any periodic station script that rotates the pins once per block. No period of the western background needs to be calculated for this search.

## What runs

The stationary script occupies negative sites. The literal appendants, then the initial tape, start at site 3. Beyond that finite eastern block everything is zero. The western tail is eventually periodic for each script, with no shared period across scripts assumed.

[Board](../../../Rule30/CopperCodaBoard.lean) proves the ordinary moving parse and unique wait. [Head](../../../Rule30/CopperCodaHead.lean) gives the retimed version. It has **one literal moving head cell at every command**, even after the last supplied stationary trial. The moving interpretation still uses an external command reader.

For a prefix length n, the installer copies samples 0 through n into chronological stationary tables. [Prefix](../../../Rule30/CopperCodaPrefix.lean) proves the exact all-ticks sensor condition. A trial j may fire only if its third observation j+20 is strictly below n. One remaining command completes the second detector window. Then the rotating suffix stays silent forever.

For [the fixed eight-phase interpreter](../../../Rule30/CopperCodaResult.lean), every report implies halting, and every positive run has finite prefixes giving arbitrarily many consecutive 40-command reports. In a diagnostic at any of the three returns, changing site 2 alone suppresses the corresponding second window.

**The samples in the western script are prepared in advance.** Their equality to the actual moving bits on this orbit does not imply a signal has traveled from those bits. They need not be at the same physical time and their order across the two computations is unrestricted. A single finite installation that accepts arbitrary later observations from the moving computation remains open.

## Verification

- `lake build Rule30.CopperCodaResult`
- `python3 -m unittest discover -s tests -p 'test_copper_coda.py'`
- `python3 -m research copper_coda`

The AVX-512 replay truncated the western field to cover 28 station returns including six silent turns. With payload `111` and a 21-sample cutoff, input `0` gave the sole match at tick 266,503. Input `01110` gave none. Both returned `000,001,010` twice at the end. This replay tests finite stationary events on a row with the literal eastern rail. The proofs establish indefinitely many moving commands.
