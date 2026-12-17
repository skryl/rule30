# Canal Runway

A single fixed receiver reads `01` at absolute sites 0 and 1 on every
tick of ordinary Rule 30. On every tape of length at most two this
is an exact eventual alarm for the cyclic program `(1, ε)` with
phase one marked. All four positive first reports are distinct and
preserve the order of the first marked launches.

| Tape | First marked step | Tick | Data tap | Physical bit | First stationary report |
|---|---:|---:|---:|---:|---:|
| 01 | 1 | 6 | 4 | 1 | 4,312,345 + 129n |
| 1 | 1 | 98 | 4 | 1 | 4,312,358 + 129n |
| 11 | 1 | 770 | 4 | 0 | 4,312,410 + 129n |
| 10 | 3 | 7,090 | 10 | 0 | 4,312,592 + 129n |
| empty, 0, 00 | none | | | | never |

The moving parser reads a full band. The literal polarity of one
marked data cell can be either 0 or 1. In each positive run, flipping
that one cell at the indicated tick invalidates the marked parse and
makes the stationary detector silent forever. These are separate
diagnostic experiments. The unedited computation takes no instructions
after its initial row is installed.

## One preparation

For any `n ≥ 0`, put `B = 41(33172+n)` and `q = B−2994`.
The finite patch starts at `41n+1` and contains 1,357,094 bits. Its
left background is the period-533 Canal wall and its right background
is zero. Only the last 37 bits carry the input. The header period is
2. Site `q+36` of the moving row at tick 1 carries the raw program bit.

Use low site first for packed integers. Start the 37-bit field at
`q` with `0x1e5f68ec78`. On a pair `ab`, write `a` into bit 32 and
`b` into bit 21 if `a=0`, bit 24 if `a=1`. These are exactly taps 1
and 4 of the installed clock. For a singleton set bit 32 to its value
and XOR the payload with 76. For the empty word XOR the base field
with 1536. No report time enters the payload. For a pair starting
with 1, taps 7 and 10 have offsets 18 and either 8 for `10` or 5 for
`11`. Add the current tick to a moving tap address to get its
absolute site.

The common part uses the period-137 steering plate from Flare Runway.
Take 30,104 sites of that plate followed by 42 bits of `0xaa9c7f2a`,
including its high ten zero bits. This is the section immediately
below `q`. The rest is one western inverse. Its boundary is supplied
by the preceding section and the fixed bare `10` field, before any
input is written. Its target at tick 33,148 is the phase-2 Canal
wall through `B`, followed by seven bits of 74.

For verification the kernel recovers the last 66,296 common bits by
forward evolution and rightmost-discrepancy uniqueness. Each trajectory
then has a checked eastern word on that same comparison row. The
four positive packets appear at the following stations and ticks.

| Tape | Station | Tick |
|---|---:|---:|
| 01 | B−41 | 33,286 |
| 1 | B−41 | 33,299 |
| 11 | B−82 | 33,480 |
| 10 | B−41 | 33,533 |

The packet regenerates every 129 ticks, 41 sites farther west.
A backward bound excludes earlier detector hits. Every silent run
enters an invariant finite set of prefixes. The comparison tick is
part of the proof and the western construction. No external cutoff
switches the detector on or off.

## Two marked launches

On `10` the first phase-one visit sees a zero. Separate edits at
the original head, this first miss, the freshly written parent at
770, the parent consumed at 818, or the marked child at 7,090 each
prevent every subsequent report.

On `11` both phase-one visits are marked, at ticks 770 and 7,058.
**Either marked-head edit alone blocks all reports.** The first edit
also changes the physical bit at the later reference tap. Flipping
that bit back at tick 7,058 restores transmission with first report
4,312,345 + 129n in original coordinates. The same effect holds for
the consumed parent and child of `10` at ticks 818 and 7,090. In the
latter experiment the recovered physical report coexists with a
damaged moving row that has no marked parse. The edited rows need
not be valid Queue encodings.

## Proof entry points

Import `Rule30.WatchHeadCanalRunwayResult` and open
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway`.
Use `works` for the source and raw-report equivalences, `four` for
positive times and direct vetoes, `firstMiss` for the late branch,
`repeated` for both marked visits, and `parentChild` and
`stillDamaged` for the two-edit diagnostic.

The communication distance can grow without bound. The word
length and the preparation time remain fixed. This does not prove a
general detector for arbitrarily late or unknown marked commands.

The [full patch builder](../runway_full/README.md) shares
the same input word and western strip. To replay the four combinations of changes directly from the
certified common interval, run either command below. Each command
checks the terminal wall, finds the packet or the lock, and uses
the proved relay delay for the remaining distance.

```sh
python -m research watch_head_canal_runway_double 11
python -m research watch_head_canal_runway_double 10 --extra 3
```

Add `--scan` to either command to run the complete absolute detector
through tick 4,312,592 + 129n on each of the four diagnostic copies.
