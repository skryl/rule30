# One Rule 30 gate for an arbitrary cyclic table

A single moving target cell can supply every instruction bit for an
arbitrary marked cyclic tag system. The target sits on a fixed ray
`j`, which means physical site `j+t` at time `t`. Its position depends
only on the number of instruction bits. A second copy of each write
occurs at a receding boundary alongside a recoverable copy of the
input. The source program and input are finite. The left background
is zero and the right background is the same 450-cell period used by
the [four-entry controller](../rom/README.md).

The main result is an exact **observed** computation.
[HeadRelay.detected and stopped](../../../Rule30/WatchHeadRelayReader.lean)
prove reachability of the designated instruction and of an empty
queue using a moving observer. Even the instruction table has left
the observer. It still measures the growing row width in binary,
waits and restarts at selected times. [HeadRelay.spurious](../../../Rule30/WatchHeadRelayLimit.lean)
proves the raw alarm fires arbitrarily late on **every** input if
that timing condition is dropped. This construction supplies no
unrestricted halting detector and proves no universality claim.

## From a program to a bit track

Let the program have `L` entries and let `d` be at least two and
at least the longest appendant length. Set `K = 4d` and `m = K L`.
Repeat each tape letter exactly `K` times. For each program entry,
pad its appendant to `d` optional slots. Each slot takes four
successive bits of the track.

| Substep | Stored bit is one when | Action on a high head and a high stored bit |
|---|---|---|
| 0 | Entry is designated | Report |
| 1 | Slot contains zero | Append `K` zeros |
| 2 | Slot contains one | Append `K` ones |
| 3 | Never | None |

Every nonempty substep consumes one bit. Low heads never emit or
report. The new tape at the next block boundary is exactly the
encoded source tape. Reports are sound even partway through the
block. [The block simulation](../../../Rule30/WatchHeadRelaySymbol.lean) and
[the two reachability equivalences](../../../Rule30/WatchHeadRelayMarked.lean)
apply to every `Plan.Target`. For the relevance of the marked source
problem see [Halava, §2.1, Lemma 1](https://arxiv.org/pdf/2611.29559v2#page=3)
and the [reduction plan](../../project/proof_plan/README.md). That external theorem is
not assumed in the local Lean files.

## The same target is written every time

In moving coordinates the update reads

```text
H(x)[r] = x[r] XOR (x[r+1] OR x[r+2]).
```

Use the [active clocks](../beacon/README.md) on the left edge.
Among the first `60m` tap distances choose the first residue modulo
60 with at least `m` members. Call the first `m` matching distances
`a[0] < ... < a[m-1]`. The [calendar](../../../Rule30/WatchHeadRelaySchedule.lean)
has offsets `δ[i] = (a[i]-a[0])/2`. Each offset is a multiple of
30, preserving the upper board's phase. Each tap passes the same
pin exactly at its offset. Its neighbor on the lower side is zero.

The [triangular compiler](../../../Rule30/WatchHeadRelayTune.lean) accepts any
requested time and value at each tap. For a prefix `z`, try appending
zero and predict that tap at its requested time. If the prediction
differs from the request, append one. Earlier taps are unaffected.
Request the control bits one tick after the respective crossings.

The [single-gate theorem](../../../Rule30/WatchHeadRelayGate.lean) proves that
the ray two below the pin takes the requested value after one tick.
When two programs first differ, the old target agrees, the pin differs
and the new target differs. These comparisons use two ordinary seeds.
They need no intervention during evolution.

A second active word contains the same control prefix and a
self-delimiting copy of the input. [The outer mount](../../../Rule30/WatchHeadRelayOuter.lean)
preserves the whole record at every positive age.
[The remote gate](../../../Rule30/WatchHeadRelayPulse.lean) matches all four
local observations, including the old target and new target. At
equal hardware dimensions, [lower half-line equality](../../../Rule30/WatchHeadRelaySeparate.lean)
at any pair of times forces the same input, the same program bits and
the same time.

## Where the observer enters

The upper board is common to all programs of fixed `K`. One channel
is silent, the other issues the two possible constant blocks in
substeps 1 and 2. The single gate chooses the channel. The upper
tiles also test the head and carry the two timing fields. The observer
uses the signal at ray 12 to recognize an empty tape.
[The fetch proof](../../../Rule30/WatchHeadRelayFetch.lean) identifies every
relevant channel bit and the report signal.

For microstep `j` and current tape `w`, write `s = HeadRom.launch j w`.
At the designated row, the age in the original seed orbit is

```text
Q s + δ[j mod m] + 1.
```

The installed finite patch starts at the first such age.
[Installation](../../../Rule30/WatchHeadRelayInstall.lean) proves the whole-row
identity and fixed periodic exteriors. The cadence `Q` is a power of
two, congruent to 2 modulo 30. It restores the near copy and is a
multiple of the outer word's period.

Measuring the moving left edge gives a normalized half-width

```text
N = 2^g + Q s + δ[j mod m].
```

The low `h` bits isolate the offset, where `h` depends only on `m`
and `h ≤ g < log₂ Q`. Clear those bits. The
[Beacon stream](../beacon/README.md) now supplies the base delay
from the other width bits and the physical timing fields. The final
duration adds the next offset and subtracts the current one. In
[the bit correction](../../../Rule30/WatchHeadRelayAdjust.lean), a wrap to the
start of the calendar borrows through the first retained pop bit.
The remaining high bits pass unchanged. The finite offset lookup
contains no source instructions.

[The deterministic reader](../../../Rule30/WatchHeadRelayReader.lean) needs
only `m`, the current row and any valid left support bound. The
terminator search uses at most `5(m+2)+1` columns. The reader
updates the support bound by twice the elapsed time. By induction
every selected row is exactly the next represented configuration.
[The equivalent trial](../../../Rule30/WatchHeadRelayTrial.lean) checks any
proposed time by bounded search over possible event chains.

This timing restriction is essential. For any source configuration
and any lower time limit, choose a sufficiently late block index
with that source phase. Its launch rank on the requested tape is
larger than the limit plus the installed age. The corresponding
future row even supports a consistent infinite observation sequence
from that alternative configuration. [Restart and continuation](../../../Rule30/WatchHeadRelayLimit.lean)
formalize this fact. Choosing the marked phase and a high head makes
the unrestricted alarm fire even on the empty input, whose intended
observations stay silent. A distinct physical validation signal is
still needed.

## Independent replay

```sh
make orbit_fast
python3 -m research watch_head_relay --bits 10010110 --backend auto
python3 -m unittest discover -s tests -p 'test_watch_head_relay.py'
```

The arbitrary-length proof uses very sparse taps. The first five
saved distances are 3, 8, 29, 400 and 87867, all distinct modulo 60.
A direct replay of a full sparse table is beyond these saved clocks.
The checks separate three questions.

* The triangular compiler is tested on all saved widths. The three
  odd taps give crossings at ticks 1, 14 and 43933. Native light cones
  check all eight programs, including the first changed pin and the
  equal old targets. These times do not preserve the upper phase.
* A separate dense eight-slot fixture does preserve that phase.
  A bit-parallel search tries all `2^19` seeds below the socket at
  rays −20 through −2. Every eight-bit string has a seed with clear
  guards at ticks `1+30i`, the desired outputs one tick later, and
  an exact return of rays −20 through 0 at tick 512. Native ordinary
  evolution checks all 256 seeds through a second round. One test
  reads a selector and a full upper board on the same physical row.
* General tables use short arithmetic fixtures with offsets `30i`.
  The tests compare compiled steps to the source, read upper ROM
  signals and check the corrected duration against the next launch
  rank. For more than eight bits the control track is a test input.
  These checks do not replay the huge lower patch of the theorem.

All Lean statements are in namespace `Rule30.HeadRelay`. Import
`Rule30.WatchHeadRelayLimit` for the complete chain.
