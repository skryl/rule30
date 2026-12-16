# One western tape for a whole family of inputs

[Repeated dispatch](DOUBLE_RELAY_BOBBIN_TRACK_POST_RESUME.md) can now
use **exactly the same initial cells below site 38 for every job**.
The input chooses only the eastern cells. A single sequence of finite
installations and appointment dates serves the entire family. The
western limit is effective when the service data are effective.

Each stage has one assigned job. On that job's orbit a generated head
passes a gate whose permit is always high. One raw bit at site 164
receives the head. The beacon at −884 then repeats it. Every job gets
arbitrarily late appointments. Changing the head cell on its emission
tick reverses the receipt and the selected beacon results.

The distinction between assigned and other stages matters. The
observer still selects times and has to know which stages belong to its
job. There is no guarantee about readings at other stages or between
the established windows. **The common western tape is infinite and
provably not ultimately periodic.** A finite autonomous installation
for the whole run remains open.

## How the shared tape is constructed

A service specifies a live cyclic tag source, the tape and eastern header
of every job, a returning period for each header, an increasing lower
bound on report ranks and a fair enumeration of jobs. The rank map need
only satisfy `rank(j) ≥ j`. Neither the current input choice nor its
termination status enters the stage construction.

1. At stage n let S be the preceding protected horizon, initially zero.
   Retain the common western prefix through site −884−S, place a fresh
   high at −885−S and leave all farther west blank. Append the assigned
   job's header from site 38 on.
2. Let w be that job's initial tape. Take binary command
   `rank(S + 1000 + length(w) + n)`. Its actual moving tap is at or west
   of −885−3S. Install the westbound courier strictly below that tap.
   The physical aperture reads `0110b`, with b supplied by the moving
   clock. In particular this stage needs no precomputed permit from
   earlier reports.
3. If the dispatch happens at T and site 164+k, then k is positive and
   its receipt is at T + 64360k. Let E be 482 ticks later. For every
   offset u from 0 through 36181+68144n the beacon matches at E+u
   exactly when b is high and u has the form 36181+68144m.
   After the last probe, set the new horizon to E+36181+68144n+3286
   and truncate the newly installed supply accordingly.

Every stage protects the earlier motion on **all** eastern continuations
through the preceding horizon at every site from −884 eastward. In
particular all assigned readings, intervention tests and earlier
source emissions persist on the limiting row. A site j can be taken
directly from stage `max(0, −j)`.

## Why no moving clock is lost

Each marker remains high on the initial tape, with at least 2S blanks
immediately west. A proposed positive moving period p fails as soon as
S ≥ p. The site two p positions west of that marker starts low, but
its right-moving ray meets the marker's left-moving front at tick p.
This argument works with arbitrary material farther east.

Successive horizons satisfy `S' ≥ 2S + 1`. The marker at stage
`floor(log₂ p) + 1` therefore suffices. This gives the finite search
bound for every new tap on every job, including ranks between assigned
commands. The same preserved markers prove that this particular
western limit cannot have an eventual period.

## Verification

The Lean namespace is `Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail`.
The modules `DoubleRelayBobbinTrackPostDovetail*` include the following
proofs.

| Module suffix | Relevant results |
|---|---|
| Tile | `Tile.fresh`, `Tile.rawClock`, `Tile.lower` |
| Send and Store | `Tile.heard`, `Tile.deep`, `Tile.store`, `Tile.length` |
| Limit | `Service.fixed`, `common`, `header`, `histories` |
| Clock | `Service.guard`, `fresh`, `aperiodic`, `commands`, `moving` |
| Read | `Service.current`, `seen`, `read`, `toggle`, `retries`, `detect` |
| Main | `Service.generated`, `ordered`, `cofinal` |
| Pin | `Pin.fixed`, `single`, `heard` |

For a source whose report bit stays high from some point on exactly
when it terminates, `detect` and `cofinal` give the corresponding
halting test using the assigned physical readings. The latter allows
an arbitrary retry choice m ≤ n at every stage.

```sh
lake build Rule30.DoubleRelayBobbinTrackPostDovetailPin
make orbit_fast preload_fast
python3 double_relay_bobbin_track_post_dovetail.py
python3 -m unittest discover -s tests -p 'test_double_relay_bobbin_track_post_dovetail.py'
```

The raw checks exercise individual mechanisms. The moving examples on
`(10,01)` use identical western material, two eastern words and the first
four commands. Each tap band is evolved by ordinary Rule 30 and verified
to toggle its lowest bit after half a period before whole cycles are
skipped. A separate one-hop run tests the common western mask. Initial
site 346 controls the aperture at site 165 on tick 181, the receipt at
164 on tick 64541 and the two beacon windows at 101204 and 169348.
Any material strictly east of that one input site is allowed. The
comparison toggles the actual data or permit on tick 181. These small
checks do not expand the full dovetailed calendar.
