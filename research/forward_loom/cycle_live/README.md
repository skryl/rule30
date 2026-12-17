# A stationary 0001 writer that runs forever

The [Cycle](../cycle/README.md) register can keep going after
the sentinel. On every unmarked input the physical row produces
a literal **0001 every 18 ticks** on sites 0 through 3. All odd
beats at site 0 remain high. Altering just the third symbol of
any such packet on a copy makes a new 11 appear six ticks later
and breaks the clock.

## Ordinary execution

Keep the cyclic program `(01, 11, 00, 0001)`, the raw expansion
b010 per letter, the 1000 sentinel and the marked-issue convention
of [Seam](../seam/README.md). Keep the 54-tick frames for raw
letters. Use the first 18 ticks of the appropriate populated frame
at the sentinel, followed by the last 36 ticks of the even
populated frame. Supply the infinite 18-tick clock after this.
The eastern word is still 616. The installer uses only the input.

If group i is the first to issue 11, sites 0 and 1 first contain
01 at 54i+22. Sites 3 and 4 simultaneously contain 11. Site 0
has its first consecutive lows at 54i+22 and 54i+23. This
observation also covers marks at the sentinel.

If there is no mark, set T = 54(|w|+1). At T+18k, for every
nonnegative k, the register begins a fresh ordinary cycle. Twelve
ticks later the first three eastern cells are zero and site 4 is
one. At T+18k+14 sites 0 through 3 contain the actual 0001 at
the front of the circulating tag tape and the word the source
issues on the fourth command of that circulation. The positions
and times are independent of the amount of pending tape.

The tag queue in this tail contains a positive number of identical
0001 packets. The physical writer does not need the count to
produce the same stream. The theorem concerns a recurrent fixed
word. Arbitrary stored words and a general cyclic tag simulation
remain open.

## One-cell diagnostic

On a copy change site 2 at T+18k+14. This turns 0001 into 0011.
Alternatively change site 4 at T+18k+12. In each case the first
spatial alarm follows at T+18k+20 and the first missed odd beat
at T+18k+21. At the spatial alarm sites 3 and 4 contain 11.
No edit is part of the ordinary encoder or detector. These trials
test propagation across a cycle boundary, without requiring a
corresponding edited tag program.

## Fixed ends

The western clock repeats `110111111101110101`. Its packed
temporal column is 179195, low bit first. Backward extension of
the adjacent columns (179195,0) gives the western supply. From
distance 20 onward, moving 930 sites farther west advances time
by two. The spatial period 8370 follows after nine shifts.
A list of 54 occurrences of 010 absorbs every frame. Thus the
periodic end can begin at distance 20+8370(|w|+1). The eastern
end is zero. The coefficient is a sufficient bound.

* [Period](../../../Rule30/ForwardLoomCycleLivePeriod.lean),
  [Sync](../../../Rule30/ForwardLoomCycleLiveSync.lean) and
  [Code](../../../Rule30/ForwardLoomCycleLiveCode.lean) certify the tails.
* [Visit](../../../Rule30/ForwardLoomCycleLiveVisit.lean) and
  [Tag](../../../Rule30/ForwardLoomCycleLiveTag.lean) match the issues.
* [Alarm](../../../Rule30/ForwardLoomCycleLiveAlarm.lean) proves both
  diagnostics for every k.

Run `python -m research forward_loom_cycle_live 0111 --cycles 5`. The
ordinary run stays quiet and either one-cell trial gives the
alarm at tick 362. Run
`python -m unittest discover -s tests -p test_forward_loom_cycle_live.py` to check the
supply, timing, changed far suffixes and late contacts.
