# Follow a generated child all the way to the origin

The [full replay](watch_head_canal_runway_full.py) checks a common
Canal installation for the cyclic appendants 1 and the empty word.
A one at the second slot is marked. Look for **01 at absolute
sites 0 and 1**, starting on the initial row and comparing every
tick. The observer needs neither a launch clock nor a tag decoder.

| Tape | First marked head | Packet ready | Station | Predicted first 01 |
| --- | ---: | ---: | ---: | ---: |
| 01 | 6 | 33,286 | 1,360,011 | 4,312,345 |
| 1 | 98 | 33,299 | 1,360,011 | 4,312,358 |
| 11 | 770 | 33,480 | 1,359,970 | 4,312,410 |
| 10 | 7,090 | 33,533 | 1,360,011 | 4,312,592 |

The empty input, 0 and 00 reach locks. For the four positive inputs
change just the marked head in separate diagnostic runs. All four
then reach locks too. This includes **11**, which had a surviving
alarm in [Fork](../fork/README.md). Five more diagnostics
change the first writer on 1 or 10, or the first miss, written
parent or parent read on 10. All five reach locks.

The [Lean proofs](../runway/README.md) cover the full arrival
times and permanent locks. Two interventions in the
same run can restore the signal without restoring the final parse.

## Reproduction

~~~sh
make preload_fast orbit_fast
python3 -m research watch_head_canal_runway_full all --preview
python3 -m research watch_head_canal_runway_full 10 --edit parent --scan
python3 -m research watch_head_canal_runway_full all --scan
~~~

* `--preview` uses the last 66,296 common cells and the 37-bit
  input. The resulting forward cones cover the terminal field,
  packet or lock, and two further regenerations on live cases.
* The default reconstructs the entire 1,357,094-bit patch. At zero
  extra distance it starts at site one. The western background has
  period 533. The east is zero. The output includes the SHA-256 of
  the patch in increasing site order as ASCII.
* `--scan` checks the full absolute detector through the latest
  predicted arrival, including every tick before the first match.
  The runner uses the available SIMD backend. This is a finite
  cross-check. Permanent silence requires the lock invariant.
* `--extra n` shifts the patch east by 41n cells and adds 129n
  ticks to each arrival. This extends the relay distance.

## What is fixed

The common strip comes from one western inversion through 33,148
ticks with reference input 10. It includes a finite 137-period
steering region. The 37 eastern cells depend on the input. In
particular a singleton uses XOR 76 on the corresponding two-bit
word ending in one. At the reference time the common phase-two
wall ends at site 1,360,052 with a seven-bit cap. The high
continuation decides whether a self-reproducing packet starts.
The preparation fixes a comparison time and the source family
has just seven tapes. An unbounded search for a marked command
is still open.
