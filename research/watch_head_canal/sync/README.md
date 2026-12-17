# A stationary test at every reached phase-one command

Import `Rule30.WatchHeadCanalSyncEdit`. The namespace is
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync`.

Use the program with appendants `0` and `1` and mark phase one.
An arbitrary word w of length m supplies original tape pairs
`1b`. Every pair reached before the first one in w appends a
zero, then tests b. For each j in range whose preceding letters
are zero, the stationary test occurs exactly at the start of
command `2j+1`. At that point j+1 genuine appends have occurred.
A one gives the first 000111 at sites 0 through 5. A zero gives
100111 and permits the next test. The detector stays silent for
all time on an all-zero word, including the empty input.

## Placement and timing

The common row uses the same period-533 medium and short upper
word as Grid, translated by a further 20 sites. At the j-th
input position, toggle the initial cell at −Tj if b is one. Only
m and j enter the position calculation. In increasing j order,
start with A = 1, B = 4 times 64^m and S = 0. For each letter
use Tj = 26(S + A + B), then replace S by S + 25A + B, A by
64A and B by 8B, using the old values on the right.

`elapsed` proves the formula from raw command durations along the
common prefix. `loaded` recovers the table. `live` and `activeMove`
prove the previous commands and the current active command.
`inspected` relates the exact same physical tick to the phase,
the mark, the detector and the data bit. `first` gives the first
success. `exact` and `moving` include permanent negative cases.
`during` proves a diagnostic at any tick along the relevant
right-moving data ray reverses that test and leaves every
earlier detector tick quiet.

Run `python -m research watch_head_canal_sync 0010 --ordinary`. The checks
on 0010 use the geometric formula and independent tag-state launch
arithmetic. Commands 1 and 3 reject. Command 5 gives the first
alarm at tick 127372772618 after three nonempty appends. The
ordinary full-delay replay checks both one-letter inputs through
tick 6682 and a diagnostic at tick 5000.

## Scope

The receiver reads the ordinary unedited row at every tick.
The moving interpretation uses a launch age and field lengths.
The geometric gaps encode the common timing of all possible
trials. They are independent of the input values. Each data ray
is a physical copy of an original input bit. The theorem supplies
no causal connection from the moving Queue tap to that copy.
It addresses a fixed two-phase program on paired original tapes.
The first enabled marked command consumes an original symbol.
