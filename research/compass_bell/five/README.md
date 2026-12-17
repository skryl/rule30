# Five-state formula programs with a stationary alarm

`Rule30.CompassBellApertureFive` compiles every finite Boolean formula
to a finite patch between periodic backgrounds. The sole detector tests
for **01 at sites 0 and 1 at every tick** of ordinary Rule 30.
Let `m` be the number of letters from the existing
[formula compiler](../../general/five_pulse/README.md), before substituting the assignment.

* A true formula first reports at tick `85680 m + 91`.
* A false formula stays silent forever.
* One tick before that deadline, site 2 contains the truth value.
* For depth `d`, the deadline is at most `1028160 · 4^d`.

These are `Quint.normal`, `Quint.alarm_iff` and `Quint.bound` in
`Rule30.Watched.Control.Motion`. The source language has constants,
variables, negation and conjunction. Installation replaces each variable
occurrence by one of two instructions, expands all instructions, then
constructs the left rail by the ordinary inverse controller. There is no
formula evaluator in that construction. The rail can change at many
sites when an assignment changes. A variable may occur many times.
The amount of controller material and its instructions are fixed before
the run. An indefinitely regenerating tag system remains an open target.

## Register

Each physical state is a 112-bit word, lowest bit on the left.
All words allow arbitrary higher bits. Four packets are available.
A packet sends a train of `d` ordinary crossings, a 48-tick pulse
specified by a number, then 21 more crossings. The first three packets
suffice here.

| Packet | d | Pulse | Output indices for inputs 0, 1, 2, 3, 4 |
| --- | ---: | ---: | --- |
| p | 5 | 272646610616303 | 1, 0, 3, 2, 4 |
| q | 6 | 111920715120607 | 1, 2, 3, 0, 4 |
| r | 3 | 246169868270975 | 3, 4, 1, 0, 2 |
| m | 4 | 258257355374511 | 0, 1, 0, 3, 4 |

The register indices used by the source formula compiler correspond
to physical indices 4, 0, 2, 3, 1 in that order. States 3 and 4 of
the source have bit 3 set. The formula compiler ends in state 3
for true and state 0 for false when started at 0.

| Source letter | Packets in time order | Source outputs |
| --- | --- | --- |
| A | qrrpq | 4, 1, 3, 2, 0 |
| B | ppprp | 3, 0, 4, 1, 2 |
| C | qqrrp | 1, 0, 4, 3, 2 |

Source letters execute from **right to left**. Each takes 4080 ticks
and moves the register left 1536 sites, covering 128 crossings.
The first register starts at site `34176 m + 25`. After `j` letters
the word begins at `34176 m + 25 − 1536 j`. It encodes the state after
executing the last `j` letters. The detector operates independently of
these intermediate readings. `Quint.site` proves the readings on the
same orbit in `Rule30.CompassBellApertureFiveView`.

After 4080 m ticks, the register crosses a further `2720 m + 2`
guard blocks to reach the stationary detector. The guard and
`Motion.deliver` exclude early reports. The final accumulator probe runs
on an actual stored bit. The zero case enters the existing protected
silent family. The left background agrees with `ground 0` at all
distances at least `155(2448 m + 3(2720 m + 2) + 9)`, independent of
the assignment. The right background is all zeros.

## Reproduction

```sh
python3 -m unittest discover -s tests -p 'test_compass_bell_aperture_five.py'
python3 -m research compass_bell_aperture_five B
python3 -m research compass_bell_aperture_five C
python3 -m research compass_bell_aperture_five ABCCABCCC
python3 -m research compass_bell_aperture_five ABBBABCBB
```

The last two programs are `formula(0, [1])` and `formula(0, [0])`.
The AVX-512 replays observed all 112 bits after every source letter and
the detector on every tick through 771270.

| Assignment | Register states at the ten checkpoints | First 01 |
| --- | --- | --- |
| 1 | 0 1 0 1 0 4 2 4 2 3 | 771211 |
| 0 | 0 3 1 0 3 2 4 2 4 0 | absent |

By default the replay truncates compilation to the light cone required
for all samples. Use `--full` to construct the entire periodic patch.
The replay checks the final silent family on a miss. The permanent
silence statement follows from Lean.

## All five-state transitions

`Rule30.CompassBellApertureFiveMaps` adds the fourth packet. It merges
state 2 into state 0 and leaves the other four inputs unchanged.
With the first three packets this realizes all 3125 functions on the
five register values with a single common geometry.

`Quint.Maps.compile` indexes a table by the five output digits in
base 5, with the image of 0 least significant. Each entry is 15
two-bit letters in time order from low to high, using 0 for p, 1
for q, 2 for r and 3 for m. Every entry takes exactly 370 crossings,
11820 ticks and 4440 sites. The script for a list of functions
executes in list order. `Maps.visits` verifies all intermediate words
for any upper suffix and any accumulator continuation.

With no accumulator continuation, `Maps.normal` proves the stationary
test for bit 3 of the final word, with first alarm at
`248220 n + 91` for `n` functions or permanent silence. For an arbitrary
acceptance predicate, `Maps.reports` installs one extra transformation,
taking a state to 1 if accepted and to 0 otherwise. In this case
`n` counts the extra transformation too. `Maps.alarm_iff` gives a
finite-patch encoding theorem.

Regenerate the packed table with
`python3 -m research compass_bell_aperture_five_maps`. The search keeps the first
script found for each triple of length, crossing count and function,
discarding crossing counts that cannot reach the final total.
Lean checks each entry against the four certified actions and its
required crossing count. The search is outside the trusted proof.
For a direct Rule 30 check on all five input states, run
`python3 -m research compass_bell_aperture_five_maps 10142`.
