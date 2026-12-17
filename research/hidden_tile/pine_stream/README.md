# A generated bit survives indefinitely through fresh Queue jobs

One physical input bit at site 66 controls infinitely many later
samples of a moving register. Every later job runs an occupied
writer and reads a newly generated child. A single intervention
on either occupied contact can change every subsequent sample.

Import Rule30.HiddenTilePineRetain. The namespace is
Rule30.HiddenTile.Pine.Stream.

## A literal input

[Stream.memory](../../../Rule30/HiddenTilePineRetain.lean) gives a finite
patch with a common periodic western exterior and a blank eastern
exterior. Fix the initial selector s to one. The two rows for
tapes 00 and 01 differ at exactly site 66. They use appendants
(ε, 1, ε) with phase 2 marked. Only a generated symbol can mark.

The first tape's writer reads b at tick 6, site 72. If b is one,
the generated child appears at tick 790, site 849. If b is zero
the third launch is empty at tick 54. For every k ≥ 0 the bit at

~~~text
tick 4323 + 9815k,   site 1 − 7156k
~~~

equals b. With a general initial selector it equals s AND b.
Launch.selector and Launch.erase prove this identity and permanent
zeros after either single-cell veto on the initial occupied tape.

Set t and j to the tick and site above. The next tape 01 begins
at tick t + 5492 around h = j − 7157. Its writer at (t + 5498,
h + 72) and generated head at (t + 6282, h + 849) are occupied
regardless of the stored bit. Launch.contacts proves both contacts
on every later job. This construction tracks a moving register.
The stationary alarm of [finite Pine](../pine/README.md) is a
separate terminal.

## Unlimited execution from one initial row

For a sequence of jobs (c,b), start instead with a selector at
site zero. Each job takes 9815 ticks and shifts the register
7156 sites west. [Aligned.nextBit](../../../Rule30/HiddenTilePineRepeat.lean)
proves the update on every job, where M is the physical mark on
that job's third launch.

~~~text
new selector = (old selector XOR c) AND M
~~~

The sequence of jobs is supplied in advance. These are fresh Queue
tapes. The live selector affects the result after each generated
contact and leaves the next raw tape unchanged.

[Stream.supply](../../../Rule30/HiddenTilePineStream.lean) constructs the
initial western row one coordinate at a time. A site i below zero
uses only jobs through a finite depth. Each inverse step depends on
the following row only at sites at least i + 16971 in the next
selector's frame. The stable and Aligned.after lemmas justify
every finite depth on the same orbit. The evolution after time
zero is ordinary Rule 30.

For a sequence with prefix n and period p > 0,
[recurring](../../../Rule30/HiddenTilePinePeriod.lean) proves the western
row is ultimately periodic by a spatial recurrence after a shifted
return. Writing K = n+p, the sum of western preperiod and period
is at most 16971K + 2^(19630K). For the installation with a
separate initial tape, [seeded](../../../Rule30/HiddenTilePineSeed.lean)
gives the bound 4323 + 16971K + 2^(8646 + 19630K). These existence
bounds can be very large even for constant inputs.

On the constant feed (0,1), consumed proves that a single veto
of either the writer or child of any job resets all subsequent
samples to zero. On (1,1), [toggled](../../../Rule30/HiddenTilePineReplay.lean)
proves that samples alternate and resume alternating from zero
after a veto. All vetoes are separate tests with one changed cell.

## Independent replay

With hidden_tile_pin and orbit_fast built, try

~~~sh
python3 -m research hidden_tile_pine_stream 20
python3 -m research hidden_tile_pine_stream 20 --veto 12 child
python3 -m research hidden_tile_pine_stream 20 --control 1 --selector 0
python3 -c 'from research.hidden_tile.pine_stream.hidden_tile_pine_stream import memory; print(memory(4, veto="writer"))'
python3 -m unittest discover -s tests -p test_hidden_tile_pine_stream.py
~~~

The replay constructs the required finite causal cones directly.
It does not enumerate the full western period. Prepares.ordinary
and Prepares.veto prove prefix agreement for unedited and edited
register orbits. The tests check actual 4340-cell tape and pulse
windows, writer and generated head bits, and selector samples.
For 20 recurrent jobs the input cone contains 339421 cells.
