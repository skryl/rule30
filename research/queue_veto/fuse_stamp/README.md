# Generated voltage probes have unique elapsed dates

Fix one compiled Track program and its clock stride. Consider the exact
[raw voltage](../../../Rule30/TrackVoltageRaw.lean) taken 2ʲ strobes after a genuine
command j. As soon as every initial cell has been consumed, **the elapsed
date identifies both the initial word and j**. This holds even when the
two words have different lengths and the measured voltages agree.

Consequently, one prearranged physical contact date cannot be shared
by two distinct generated probes on these clocks. The result concerns
this precise voltage convention. It permits asynchronous receivers,
other clock speeds, and observations at other delays.

## Argument

Let A be the initial age and S the elapsed voltage strobe count.
For the current tape v, the age equation gives

    A + S = 2^(j+1) (body(v) + 3).

[Lengths](../../../Rule30/QueueVetoFuseTrackStampWidth.lean) at the first
generated command and twelve commands later separate words of different
sizes. For n input letters, command 8n has 12n generated cells. After
another twelve commands there are 12n−4, since the first record writes
one eight-cell output. Thus the [first twelve generated dates](../../../Rule30/QueueVetoFuseTrackStampRange.lean)
are too early to be generated dates on any longer word.

For equal dates the age equation forces agreement of low bits of A.
In [base 256](../../../Rule30/QueueVetoFuseTrackStamp.lean), each source bit b
contributes the digit 256+b to the encoded body. When both inputs have
length n, 8n low body bits determine the whole word. Against a longer
word one additional digit can carry. Nine more bits suffice for an
extension by one letter, ten more for any longer extension. The date
separation supplies these bits on the shorter word. On the longer word
the first generated head is low, supplying one extra bit at the sole
boundary where it is needed.

[Uniqueness](../../../Rule30/QueueVetoFuseTrackStampUnique.lean) then follows from
strict growth of probe dates on a fixed input. The argument assumes
genuine commands. Unscheduled ticks still produce aliases, and no local
authentication circuit follows from knowing a date is unique.
[Finite tests](../../../tests/python/queue_veto/test_queue_veto_fuse_stamp.py) also demonstrate
equal dates before the input has been consumed.
