# A remote physical input enters the Pitch register

Changing only initial site +209 chooses the bit that reaches the
[Pitch Carry](../pitch_carry/README.md) pin. The entire initial packet,
the old pin and the complete western command tape agree. The new bit
survives an arbitrarily long preset wait. Rule 30 brings it back west
and restores all twenty register cells including the new pin. The
register then runs for infinitely many slots with any fixed Carry policy.

This is one independently set **initial** bit. The wait and subsequent
policy are common to both values. The circuit still needs a way to write
new bits into the eastern storage during execution, release them repeatedly
and distinguish a halt at a stationary site. Universality remains open.

## Where to look

Choose any integer m ≥ 0. A block lasts 39 ticks and shifts the register
18 cells west. The leftmost cell of the initial register is −12. The
initial 228 cells −12 through +215 suffice. Every cell farther east can
be chosen freely.

| Event | Tick | Physical site | Value |
| --- | ---: | ---: | --- |
| Initial input | 0 | +209 | b |
| Launch | 348 + 390m | 50 − 180m | b |
| First return to the moving pin | 741 + 390m | −343 − 180m | b |
| Full register restored | 780 + 390m | −361 − 180m | b |

The first five 13-tick turns load the two phases of the eastern storage.
Every further five-turn wait complements the phase. The western commands
insert 2 + 6m such waits, leaving the data unchanged. The ordinary
twenty-cell packet is identical at every wait boundary in the two runs.
A common 45-turn release then takes the signal along the
[westbound route](../east/README.md) and adds a final three turns to bring
the full packet back into alignment. The third table row is also
checked directly in the replay. The Lean handoff uses the fourth row.

The returned carry is true and the pin is b. Choosing the constant policy
(r,t) = (1,0) presents b again at every subsequent slot and all the
selected lamps. A separate diagnostic flips the one launch site after
sampling it. This reverses the full received bit and every later copy
under the constant policy. Neither ordinary orbit requires any edit.

## Lean results

The namespace is `Rule30.DrumEast.Connect`.

- [Storage](../../../Rule30/DrumEastStore.lean) proves the input bit controls one
  of two eastern phases for arbitrarily many waits.
- [Transfer](../../../Rule30/DrumEastReceive.lean) checks the whole 45-turn
  release for both inputs and both intervention choices. It preserves
  every unread command.
- [Installation](../../../Rule30/DrumEastInstall.lean) proves `oneSite`,
  `exterior` and `live`. The final result is Carry.Live on the actual
  orbit, for an arbitrary future control policy.
- [Causality](../../../Rule30/DrumEastCausal.lean) locates the actual launch
  cell and proves that toggling this cell gives the opposite pin and
  another full Carry.Live instance.
- [Repetition](../../../Rule30/DrumEastConnect.lean) proves `onward`, `periodic`,
  `repeatBit` and `repeatReversed`. An eventually periodic Carry policy
  suffices for an ultimately periodic western tail.

## Replay

```sh
make orbit_fast
python -m research drum_east_connect --delay 0 --bit 1 --slots 4
python -m research drum_east_connect --delay 3 --bit 0 --slots 3
python -m unittest discover -s tests -p test_drum_east_connect.py -v
```

The finite replay loads only the prefix of the western tape needed for
the requested slots. It checks every 19-cell command, all 228 cells at
each wait boundary, both returns, each full Carry register and both
sampled lamp columns for every group. The replay uses size R ≥ 2,
corresponding to n = 4R − 2 in Lean.
