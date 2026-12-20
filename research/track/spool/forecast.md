# A single bit signals the next halt

[Source theorem](../../../Rule30/TrackSpoolForecastFixed.lean) ·
[One physical board](../../../Rule30/TrackSpoolForecastReload.lean) ·
[Equal-width example](../../../Rule30/TrackSpoolForecastCompare.lean) ·
[One-cell test](../../../Rule30/TrackSpoolForecastSwitch.lean) ·
[Replay](forecast.py)

The original fixed eight-rule table now has an exact halt signal.
Look at **letter 162,321 of the strip selected for each rewrite**,
counting from zero. This letter is high on exactly one operation if
the encoded two-counter program halts. It is low throughout every
nonhalting computation.

One Rule 30 board can use this letter to sound a stationary alarm
while displaying the complete rewrite. The proof over arbitrarily
many operations uses **an external transfer to a fresh board** after
each one. Rule 30 universality remains open.

## Where the bit comes from

A controller operation can cover many tag passes. It is one part
of an interpreter instruction. Start with its incoming binary word
u before the eight-cell X encoding. The number h counts the factors
of two in the length of u. Select letters at these addresses.

    strip[j] = u[2^(h+2) × j + 2^(h+1)]

The eight rules carry out this selection by repeatedly taking
alternate letters. Each selected 0 writes a single 0. Each 1
writes a copy of the same fixed program word P. Concatenating
these writes gives the new binary word.

The compiler encodes a control letter by the offset where it
places P inside a padded block. After each live rewrite,
the very first block is a shadow, a copy of the next control
letter. It comes before any extra padding. In the first 1,048,576
positions of the selected strip there is exactly one high. Its
location is 3 + 3 × the identifier of the next control letter.
[The invariant](../../../Rule30/TrackSpoolForecast.lean) applies
to the ordinary compiler input and persists through arbitrary
live operations. [The one-hot test](../../../Rule30/TrackSpoolForecastMask.lean)
also applies to other finite controllers.

The [fixed interpreter](../../double_relay/bobbin_universal_binary/README.md)
exits through program counter 173 with X positive and Y zero. Its
first cell has no X pointer, does have the Y pointer, and carries
the first-cell flag and the start phase. Its compressed identifier
is 312 × 173 + 104 + 26 = 54,106. Therefore the position is
3 + 3 × 54,106 = **162,321**. Lean proves both that every source
halt reaches this letter and that seeing it forces the next
operation to stop. On the final stop operation and after it, the
strip has no high letters. See [the interpreter exit](../../../Rule30/TrackSpoolForecastFinish.lean),
[the leading letter](../../../Rule30/TrackSpoolForecastLead.lean) and
[the exact correspondence at every operation](../../../Rule30/TrackSpoolForecastPin.lean).

## One board and its limit

The [physical mask](../../general/lamp_stop/MASK.md) uses one data
packet per selected letter. Only one address is enabled. Every other
classifier preserves the accumulated answer. On a separate part of
the same spacetime diagram, a fixed sampling plan reads the full
X-encoded substitution. The monitor itself only checks the eight
cells from −6 through 1 on every tick for `00101011`.

    input word
        │  select addresses using the length
        ▼
    one initial Rule 30 row
        ├── generated mark ──► stationary pattern every 17 ticks or silence
        └── scheduled display ──► externally read and compact the X records
                                         │
                                         ▼
                              new word for a new installation

The first possible pulse is at 216 × (2|P| + 6|strip| + 4) + 21.
It repeats forever on a hit. A miss is silent forever. The [composition
proof](../../../Rule30/TrackSpoolForecastReload.lean) does not use
the source step function to compute the next word. It still needs
a sampling schedule, removal of vacant slots, a new length-based
selection and a fresh installation. Closing that path on one
autonomous orbit is the central open problem.

## Two equal-length arrays

Both examples use the same 719-instruction interpreter with X = 1
and Y = 0 in its four-cell check stage. Both instructions test Y
and take their zero branch. They represent valid internal states.
They are not claims that these are the entry states of two complete
user programs.

| Current label | Next label | First high in the strip | Bit 162,321 | Stationary output |
| --- | --- | --- | --- | --- |
| 1 | 35 | 33,153 | 0 | Always silent |
| 61 | 173 | 162,321 | 1 | Pulses every 17 ticks |

The direct arrays have 17,592,186,723,893,248 bits apiece before
X encoding and select 524,288,020 letters. On both boards one
generated mark lies at site 345,922,961,726 on tick
1,519,964,917,934,454,425. On a diagnostic copy, flipping just that
cell reverses the whole alarm trace. The first possible pulse
is on tick 1,519,965,597,201,361,077. [Lean proves these numbers](../../../Rule30/TrackSpoolForecastSwitch.lean)
by exact arithmetic and local Rule 30 evolution. The observations
on the unchanged boards require no intervention.

## Reproduce

```sh
python3 -m research.track.spool.forecast
python3 -m unittest tests.python.track.test_track_spool_forecast
lake build Rule30.TrackSpoolForecastSwitch Rule30.TrackSpoolForecastReload
```

The replay reads one incoming X bit, then independently executes
the binary substitution and decodes its entire controller array.
It repeats the check after actually generating the check stage from
the preceding operation. It uses compressed strings for these enormous
arrays. The [mask replay](../../general/lamp_stop/MASK.md) evolves
small boards directly. A [separate two-pop test](herald.md) uses
a fixed extra input prefix and no strip address.
