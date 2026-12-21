# Two generated bits that switch places

A count from a [15-tick receiver](spindle_portal_shade.md) supplies
two actual Rule 30 cells. Each subsequent instruction can replace
the pair by **any function of both old bits**. All 256 instructions
take 47 ticks and consume 68 rays. The register cells are on moving
rays and a new pair is available at the same phase after each slot.

The [three-way classifier](spindle_portal_shade_junction.md) can
incorporate a fresh block of independently placed bits at every
stage. This construction keeps a second live bit across operations.
It uses independent input records in its initial block and prepares
the following instructions together. Their preparation is independent
of every data bit.

## Try a program

The first argument is a binary input word. Count the ones, saturating
at three. Each four-digit command gives the outputs on states 0, 1, 2
and 3 in order. Here `0213` exchanges the bits, `1302` exchanges and
inverts one, and `0130` tests the bits with a conditional borrow.

```sh
python -m research.track.spool.spindle_portal_shade_latch 11 0213 1302 0130
python -m research.track.spool.spindle_portal_shade_latch 11 0213 1302 0130 --flip 0 1
python -m unittest tests.python.track.test_track_spool_spindle_portal_shade_latch
```

The table shows the AVX512 observations for both runs. Bit x is
the eastern cell, y the western one, and the state is x+2y.

| Tick | Site x | Site y | Ordinary state | Diagnostic state |
|---:|---:|---:|---:|---:|
| 1151 | −494 | −498 | 2 | 2 |
| 1198 | −515 | −519 | 1 | 0 |
| 1245 | −536 | −540 | 3 | 1 |
| 1292 | −557 | −561 | 0 | 1 |

The diagnostic changes just site −498 immediately after sampling
tick 1151. In the ordinary run, the first exchange transfers its one
to the opposite side of the next register. Changing either generated
bit at any command boundary has precisely the effect of rerunning
the remaining commands on the changed state. The ordinary board has
no such interventions. Option `--swap` exchanges the initial two bits
in the loader at the same time and width.

## From a count to the register

Ray d at tick t is absolute site `t−d`. For m input bits and k commands
the initial patch has `224+713m+68k` sites ending at site 0. Both
exteriors are zero. The records start at ray 22. Each chooses one
of two fixed 713-ray words. At time `4+495m`, the count enters the
receiver on ray `22+713m`. A 90-ray plate downstream of the receiver
forces a common 81-tick history, then exposes the following bits at
tick `145+495m`.

| Count | Ray 199+713m | Ray 200+713m | Default state |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 0 | 0 | 1 |
| 2 | 1 | 1 | 2 |
| ≥3 | 0 | 1 | 3 |

The first bit is the complemented low digit. The second is the
carry. On three inputs this is a full adder. The same local
computation also produces a short distinguishing temporal pattern.
A 23-ray adapter consumes that pattern and presents both bits in
the order selected at installation.

After j commands read the five consecutive rays starting at
`219+713m+68j` at tick `161+495m+47j`. In increasing ray order
the cells read `x011y`. Each operation restores all three middle
cells. The runner displays west-to-east windows, hence `y110x`.

## What moves the data

The simplest conditional toggle uses six new rays, word `0x2e`,
and four ticks. It flips x if y is zero. A 34-ray word
`0x187f200cf` sends `(x,y)` to `(1−y,x)` in 24 ticks. This
second operation lets either end control the other. For all four
inputs it emits exactly the same prior trit sequence
`121222021202021201212120` at the next cut. That common prefix
allows a fixed next instruction to be prepared before the data is
known. Both transfers work for arbitrary cells east of the register.

Ten small transfers suffice for the compiler. The Python search
keeps one program for each attainable combination of elapsed time,
occupied width and four-state function. It finds the full set at
47 ticks and 68 rays. The Lean kernel checks the independent packed
table against each of the 256 functions, the spacing and the timing.
The Python replay tests every function on all four input states.

## Proofs and limitations

- [LatchSum](../../../Rule30/TrackSpoolSpindlePortalShadeLatchSum.lean)
  and [LatchPort](../../../Rule30/TrackSpoolSpindlePortalShadeLatchPort.lean)
  generate the raw count bits and the register.
- [LatchAction](../../../Rule30/TrackSpoolSpindlePortalShadeLatchAction.lean)
  proves the local commands on arbitrary continuations.
- [LatchOrbit](../../../Rule30/TrackSpoolSpindlePortalShadeLatchOrbit.lean)
  proves the finite board, independent field encoding and literal states.
- [LatchEdit](../../../Rule30/TrackSpoolSpindlePortalShadeLatchEdit.lean)
  proves the support and effect of one optional bit change.
- [LatchMap](../../../Rule30/TrackSpoolSpindlePortalShadeLatchMap.lean)
  and [LatchSlots](../../../Rule30/TrackSpoolSpindlePortalShadeLatchSlots.lean)
  prove the compiler, dimensions and all intermediate visits.

Timing and patch length grow linearly with input and program length.
Preparing the instructions uses up to quadratic work in patch width
via a backward sweep. Instruction changes can affect later encoded
words. Input changes stay local. The program length is fixed before
launch. Only two bits of live state are passed between its operations,
and there is no stationary halt test here. This result alone establishes
neither a growing work register nor universality.
