# Bell stationary detector checkpoint

Six draft Lean modules have been checked individually with Lean 4.19.0.
Their names start with `Rule30.CompassBellAperture` and end in
`Wall`, `Step`, `Run`, `Tape`, `Lock` and `Relay`. Their namespace is
`Rule30.Rotor.Front.Pair.Compass.Bell.Aperture`. No integrated build,
axiom audit or independent native replay was run for these drafts.

## What is proved

For period T ≥ 3, site −1 is intended to stay high except at phase 1.
Solving westward gives a fixed left half-line with an effectively bounded
periodic tail. A pair of consecutive zeros at −1 reports a NOR of sites
0 and 1. Each miss restores the entire left half at tick T. For an
arbitrary right tape the theorem `correct` proves an eventual report
exactly when the evolving upper tape begins a pass with two zeros.
`Waiting.first` gives the first report's starting tick T·n+1.
For a blank-ended word the update prepends T control bits and applies G
T times. It is injective and moves the top one T places outward.
`Copies.commutes` proves that prepending a full wall period preserves the
upper computation on a miss.

**Apertures spaced T ≥ 10 ticks apart can only report on the first pass.**
`forced` uses nine high ticks to fix the next pair. `single` rules out a
later report on this design, including T=13. `sharp` shows a later report
at T=9 with input 34. This excludes the simplest 13-period filter for
the raw Bell output. No equivalence between later tape tests and genuine
cyclic tag launches has been established.

## Reproduction

Once the draft modules are placed in `Rule30/`, run these from the root.

```sh
lake build Rule30.CompassBellApertureLock Rule30.CompassBellApertureRelay
cd wip/checkpoint/bell-station/experiments
python3 qstat-shore-nor.py
python3 qstat-shore-lock.py
python3 qstat-shore-7.py
python3 qstat-shore-7hit.py
```

The Python files are exploratory scripts. Run them from their own
directory since some load sibling scripts directly. `.txt` files hold
selected numerical outputs. Optional symbolic searches use Z3. The
`82` scripts explore a period-82 glider and `graph`, `drop` and `walk`
explore shielding by finite suffix sets. The `priority` directory saves
older paused 101-cell work for `CompassPriorityClock` and
`CompassPriorityApproach`. It needs the repository root on `PYTHONPATH`.

## Next open steps

* For T=3, the 12-bit block `0xc87` has its low bit first. Preliminary
  enumeration of 14-bit prefixes with all eight 3-bit extensions each
  pass suggests a first NOR at pass 10 when the next two bits after
  that block are zero. The prefix counts through pass 10 were
  1, 2, 3, 5, 8, 10, 11, 17, 25, 35, 45. Certify this transfer and
  combine with `Copies.commutes` to delay an arbitrary first match.
* At T=7 the 15-bit block `0x6332` gives large, data-dependent delays.
  Neither eventual arrival nor an infinite family of successes has
  been proved for the measured inputs.
* Align a real Bell launch by placing the upper rays 10 and 11 at sites
  0 and 1. The later passes need an autonomous means to recognize the
  subsequent true commands. The construction must retain the necessary
  program and input information and exclude all off-schedule reports.
