# Two literal bits for the QueueVeto pair

For the [QueueVeto tapes](../veto/README.md) the following two
installations have the same startup. The first runs forever and
the second ends with a separate terminal detector. Only **sites
36 and 38** vary when the two highlighted inputs vary. This holds
for the entire row, including both exteriors.

Write the source tape as

```text
01000 01000 01000 (00000)^r a1000 (00000)^s b0100
```

Let N = 5(r+s+5), P = 69,537, and choose any q ≥ 0. The two gap
lengths are recovered from the tape. Starting at zero-based index 15,
count the zeros before the first one and divide by five, rounding
down. This gives r even when a = 0. The length determines s. The
compiler takes a and b from positions 15+5r and N−5.

## From a raw row through the final detector

At time zero the sites from 36 to 46 contain the little-endian
eleven-bit word 1400 + a + 4b. A common western strip supplies
the six commands

```text
327684 327684 327684 389105 327684 327684
```

They return the three-bit register (a, b, 1) at tick 78 and restore
the requested western continuation. The local routing check allows any continuation
and any cells east of site 46. Both compilers fill that eastern
region with zeros.

* [Pins](../../../Rule30/TagRelayVetoPins.lean) verifies the four raw cases
  and excludes every false detector start during the 78-tick setup.
* [Cone](../../../Rule30/TagRelayVetoCone.lean) gives a single encoding with
  a periodic western exterior for all four inputs at fixed r,s. This
  version runs indefinitely. Its western period can depend on r,s.
* [Fixed](../../../Rule30/TagRelayVetoFixed.lean) gives one encoding for each
  choice of q. All lengths, gaps, choices and q use **the same
  period-101 western stock and the same blank east**. The finite
  encoding contains n = N+5+q returns. Its patch ends at 46 and
  starts at −963 + 10T − 101⌊T/5⌋ with T = 1043 + Pn. The width is at
  most 11,649 + 709,278n. The compiler uses the initial tape and q
  without running the source.
* At all points (j,t) with **j−t ≥ −54,010−Pn** the finite and
  infinite version agree, including when the same pin is forced
  at any one return. This includes the head readings and the short
  alarm at the final return. The long terminal word extends outside
  this common region.

For 0 ≤ k < n, site **1184** at tick **67,065 + Pk** is the
actual source head, with zero on empty. The short detector fires at
**1043 + Pk** exactly for N+4 < k ≤ n and ¬a ∧ b. The long
detector fires only at T and only on ¬a ∧ b. Both are exact for
all time, as spatial patterns or as words of 18,080 and 69,475
samples at site **−850**. The source predicate is a one at phase
four. The two exchanged tapes 10 and 01 both leave the same 00100
queue at k = N+5.

## Interventions on the same installed row

[Switch](../../../Rule30/TagRelayVetoSwitch.lean) proves that the changed
contact resumes the given script and preserves the western sensor
through the remainder of the turn. [FixedEdit](../../../Rule30/TagRelayVetoFixedEdit.lean)
covers detector words crossing startup or the edit. The following
are theorems in [Effect](../../../Rule30/TagRelayVetoEffect.lean).

* `independent` forces either admission to v. The generated bit
  at k = N+4 becomes ¬v ∧ b or ¬a ∧ v, respectively.
* `forceReport` sets the generated bit itself to v on the exchanged
  pair. Every short report from k = N+5 through n, and the final
  long report, then follow v.
* `quench` changes a later renewal from one to zero at k = N+7+5u
  whenever 2+5u < q. This leaves all reports through k intact and
  clears every later report, including the terminal one.

For the latter two tests the exact effect on the sensor is known
at **every tick**. Only the changed return reports differ, at
1369 + Pk. The physical edit touches a single cell at the selected
time. Its unedited value is sampled just before the change.

## Reproduce

```sh
lake build Rule30.TagRelayVetoEffect
python3 -m unittest discover -s tests -p test_tag_relay_veto_fixed.py -v
TAG_VETO_FIXED=1 python3 -m unittest discover -s tests -p test_tag_relay_veto_fixed.py -v
python3 -m research tag_relay_veto_fixed 0100001000010000100010100 --extra 3 --flip 32
```

The raw tests use `orbit_fast` and `preload_fast`. The short test
compares a full stock plate with the finite observation cone after
one test command. The extended test uses three 33-return cones,
each sampled at every tick for 2,365,441 ticks. The 01 trace and
the 10 trace with the trial forced high agree on the entire column.
Clearing the first renewal on 01 removes the terminal report at
2,295,764. Pass `--full` to build all exterior padding as well.
The Python source run is used only as a check on the physical trace.

The two independent digits are live. The remaining older symbols
and gap positions determine the western script. The renewable tail
here has five phases and bounded source storage. This does not
supply unbounded cyclic tag memory or a fixed west for the
indefinite run over every pair of gaps.
