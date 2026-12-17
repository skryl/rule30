# A width-selected Track alarm

Take the eight-phase Track program for a word `P` of length
`5·2^s` with a high bit at zero-based position `2·2^s`. One
example is `10110`. For **every** input `w` of length `5·2^h`
with `h ≥ 10`, Rule 30 has a finite patch between fixed periodic
backgrounds with the following properties.

* The unmodified binary cyclic tag machine starts at the actual
  first command at tick zero. Each launch has a unique moving
  parse of its entire tape. Different inputs of the same width
  have different physical initial rows.
* A high at index `2·2^h` selects an indefinitely recurring
  computation. The stationary sites 0 and 1 never display 01.
* A low selects exhaustion. The same fixed pair first displays
  01 at the proved time after the true empty launch.
* All other letters are arbitrary.

[The formal alarm](../../../Rule30/CopperGuardTrackAlarm.lean) and
[simulation](../../../Rule30/CopperGuardTrackSimulation.lean) use the
existing [Track recurrence](../../../Rule30/TrackSignalAnchor.lean).

## Where the decision comes from

The thinning rounds each retain alternating entries. The second
X records at successive boundaries carry original bits at indices
1, 2, 4, ..., `2^(h+1)`. In every case a real eight-command read
appends a new packet at the tail. At the final three-letter stage
the substitution pass drops the two outside letters. The center
selects either `P` or a single zero. The latter takes exactly forty
more raw tag commands to disappear.

The [Duet controller](../duet/README.md) has an independent
copy of the power-of-two input letters. It can run arbitrary
four-state transitions on the first `h+1` letters of that list.
The last transition exposes both an independently chosen predicate
of this state and the complement of the selected bit. Both output
registers and all intermediate states have explicit physical sites.

The chosen command rank is fixed by width. Its first X cell is
the complement of the selected bit. Its actual raw launch tap
and the later incoming signal on that same moving coordinate both
equal the selected bit. A [diagnostic launch flip](../../../Rule30/CopperGuardTrackEdit.lean)
erases the corresponding head parse and reverses the later sample.
A separate flip at the later crossing suppresses the alarm forever.

This result uses a known family of scheduled contacts. The controller
receives copies of input bits during installation. The moving head
does not supply the Duet instructions dynamically. The two diagnostic
flips do not assert that an isolated launch flip alone suppresses the
alarm. An arbitrary track computation without an advance choice of
the decisive opportunity remains open.

## Verification

Build `Rule30.CopperGuardTrackUnique` with Lake. Run
`python3 -m unittest discover -s tests -p 'test_copper_guard_track.py'`.
The tests independently replay raw tags and small four-state light
cones. For `P=10110`, `h=10` and `w=(10)^1024 b 0^3071`, the common
rank is 204,708. The low branch empties at command 204,832. The high
branch reaches the recurrent input at 204,824 and returns at 205,048.
These are command counts, not Rule 30 ticks. The full physical
installation is covered by proof, beyond practical direct replay.
