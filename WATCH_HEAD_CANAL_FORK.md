# Canal Fork

One western preparation handles every two-letter tape for the cyclic
tag program `(1, ε)`. Phase one is marked. The observable is the first
ordinary tick with `01` at absolute sites 0 and 1, scanned from time
zero. The following times hold for every integer `n ≥ 0`.

| Tape | First marked command, zero based | Tick at the moving head | First stationary report |
|---|---:|---:|---:|
| 00 | none | none | never |
| 01 | 1 | 6 | 1,036,049 + 129n |
| 11 | 1 | 770 | 1,036,192 + 129n |
| 10 | 3 | 7,090 | 1,063,869 + 129n |

On `10` the tape after each command is `01`, `1`, `1`, then empty.
The first visit to phase one reads a zero. The phase-zero command
that follows consumes the first generated 1 and writes the next
one. This child supplies the first marked command. The distinction
between the two generations is verified by the parser, the command
durations and their moving sites.

## Layout

Put `K = 8192+n`, `B = 41K` and `q = B+16−7090`. The clock has
period 2. Site `q+26` at moving time 1 supplies the raw program bit.
The bare upper word starting at `q` is `0x4449d07`, low site first,
followed by zeros. Prepare the western part once using the inverse
boundary trace of this bare word through tick 7,089. The terminal
target is the phase-zero Canal wall through `B`, followed by the
15 bits of 4564. No input bit is needed for this preparation.

Overwrite sites `q+22` and `q+17` with the two literal tape bits.
These are taps 1 and 4 of each actual installed clock. All other
sites are identical. The resulting finite patch starts at
`41(1089+n)+1` and contains 284,175 bits. Its left background has
period 533 and its right background is zero. On the late positive
the parent tap is `q+7` and the child tap is `q`. Add the current
tick to any tap address to find its absolute site.

## Single-site interventions

Each row below describes an independent experiment. Flip exactly
one bit at the stated tick and then run ordinary Rule 30.

| Tape | Tick | Tap | Original bit | Subsequent stationary response |
|---|---:|---:|---:|---|
| 01 | 6 | 4 | 1 | silent forever |
| 10 | 770 | 4 | 0 | silent forever |
| 10 | 770 | 7 | 1 | silent forever |
| 10 | 818 | 7 | 1 | silent forever |
| 10 | 7,090 | 10 | 1 | silent forever |
| 11 | 770 | 4 | 1 | same first report as the original |

All three edits preceding the late positive change its later head
to zero and destroy its marked parse. All three direct marked-head
edits destroy the corresponding marked parse. **The stationary
alarm survives the edit on 11.** Its normal timing alone does not
establish causal detection of that particular read.

See the [independent forward replay](WATCH_HEAD_CANAL_FORK_FULL.md) for commands, exact edit sites and finite scans.

## Proof

Import `Rule30.WatchHeadCanalForkResult`. In the namespace
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork`,
`works` gives the source and raw-observer equivalences, `occupied`
links the exact occupied launches to the first stationary reports,
and `earlyVeto`, `firstMiss`, `lateVeto` and `survives` give the
intervention results. The general `noOne` lemma applies to any Fast
clock. At a true-head launch, if the highest changed site is the
data tap then no true-head parse remains at any address.

The kernel recovers one common 14,600-bit interval by checking a
forward evolution and applying rightmost-discrepancy uniqueness.
After exactly 7,090 ordinary ticks, each trajectory has an intact
western station with a checked eastern field. Separate calculations
prove either a permanent lock or delivery through arbitrarily many
further stations. A backward bound excludes earlier false alarms.
The comparison time and station indices occur in the proof only.

The distance parameter extends the communication path. The tape
length, source command positions and prepared comparison time
remain fixed. No unbounded search for an unknown mark is claimed.
