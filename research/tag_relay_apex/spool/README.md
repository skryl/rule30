# A generated 0110 drives the next 0110 write

[Spool](../../../Rule30/TagRelayApexSpool.lean) implements the ordinary cyclic-tag
program `(01, 0110, 10, ε)` on eight starting words, including `010`.
Every visit pops one digit, appends the current rule on a high digit
and advances the cursor modulo four. An empty queue stays empty.
The four western commands repeat on a common background, independent
of the input, the decisions and any diagnostic edits.

For `010` the following sixteen visits repeat forever.

    010     10      00110    0110
    110     1001    0010110  010110
    10110   011001  11001    100110
    00110   0110    110      1010

Visit 1 appends `0110` behind a surviving zero. These four digits reach
the head at visits 3 through 6. The first high selects the `01` append
at visit 4. The second high selects a new `0110` at visit 5, after
the surviving `001`. Thus the tape grows to seven digits and later
shrinks to two. The raw append decisions always occur at the same site.

## Literal measurements and feedback

Visit n starts at T = 541959 n. [Read](../../../Rule30/TagRelayApexSpoolRead.lean)
proves all of these measurements at every visit. The data and length
addresses depend only on n modulo four. Each listed bit is active high.

| Tick | Sites | Meaning |
| --- | --- | --- |
| T | 0, 1, 5, 16, 20 | Stationary phase, decoded with the cursor |
| T + 702 | `lengthSite`, three sites | Binary length, low bit first |
| T + 795 | `dataSite`, seven distinct sites | Live digits followed by zeros, head at −476 |
| T + 440031 | 42512 | Append control, high sentinel on empty |

[Feedback](../../../Rule30/TagRelayApexSpoolFeedback.lean) proves that every
occupied slot r of the data row reappears at the head after r visits,
then controls that visit's append. This holds through arbitrary
intervening legal replacements. All high samples may be cleared.
On the first and fourth cursors either value may be substituted.

[Delay](../../../Rule30/TagRelayApexSpoolDelay.lean) gives a second experiment.
Starting from `010`, allow an arbitrary new control u at every
`01` cursor and leave all other samples alone. With a leading bit a
and suffix `10` for b = 1 or `0110` for b = 0, four pops transform
(a,b) into (b,¬u). The input ¬u therefore controls the `0110` append
five visits later and reappears at the original cursor after eight
visits, even when the intervening `01` control is independently changed.

## A one-cell comparison with a permanent consequence

[Cycle](../../../Rule30/TagRelayApexSpoolCycle.lean) and
[Causal](../../../Rule30/TagRelayApexSpoolCausal.lean) prove this comparison
on any lap k. At visit 16k + 5, clear exactly the high at x = 42512
and T + 440031. In 101928 more ticks the stationary word is `001`
instead of `0010110`. There are no further interventions. The edited
orbit then reads `01, 1, 01, 1, 10, 0, ε`.

The same [literal detector](../../../Rule30/TagRelayApexSpoolAlarm.lean) on sites
−149961 through +28 fires exactly at empty visit boundaries. The ordinary
orbit never fires. From the changed row, the first hit is 3895641 ticks
later, followed by a hit every 541959 ticks. The proof covers every tick
and imposes no bound on k.

This is a [finite dictionary](../../../Rule30/TagRelayApexSpoolCode.lean) with
32 legal cursor/word pairs. Length is at most seven. The construction
exhibits repeated generated choices and variable data within this bound.
It does not give an unbounded queue.

## Replay

    python -m research tag_relay_apex_spool
    python -m research tag_relay_apex_spool --flip 5
    python -m unittest discover -s tests -p test_tag_relay_apex_spool.py

Both six-visit commands ran as single 3251754-tick Rule 30 cones with
the same initial word and western continuation. Both measured `010011`
before edits. The first delivered `010011` and ended in `0010110`.
The second delivered `010010` and ended in `001`. The fast tests cover
every dictionary entry, both eastern tails and all legal table choices.
Set `APEX_SPOOL_FULL=1` to include both long cones in the test suite.
