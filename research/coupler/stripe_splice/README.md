# A computed bit starts a second countdown

A [relay](../stripe_relay/README.md) holding `10` used to lose the leading
signal of its first write within two ticks. Change only the cells west
of that receiver. The result can now travel west as far as desired and
control the next movement of the growing word's boundary.

The input is a finite patch between a stationary alternating west and
an all-zero east. Both branches use ordinary Rule 30 throughout. Once
the patch is placed, no observer writes a cell, waits to start the next
operation, or chooses an address.

## Single-cell experiment

Take any positive gap `k` and any nonnegative integer `m`. Write

    U = 8 + 6k         P = 24 + 12m         n = 3m + 1

Place the receiver at `P−U` and the remote command at
`P−U+12(k+1)`. In the following two runs the only initial difference
is the first bit of the command. Every site west of the receiver is
initialized by the same formula for both settings.

| Remote command | Receiver inputs at U−1 | Written at (U, P) | Release after zero |
| --- | --- | --- | --- |
| 01 | 100 | 1 | 8 ticks |
| 11 | 101 | 0 | 4 ticks |

The two rows agree strictly west of P at tick U. For every
`0 ≤ t ≤ 4+2n`, their leftmost difference is at `P−t` on tick
`U+t`. The statement allows arbitrary different suffixes after P
in the two launch rows. The actual written cell is essential to the
later choice.

By tick `U+4`, the normalized word starts with `4n+2` zeros and
`110b`, where b is the written bit. Every two ticks a positive count
falls by one. On tick `U+4+2j` for `0 ≤ j ≤ n`, site `2j+13` is high
exactly for `j=n`, and site `P−4−2j` contains b. Starting on that same
tick, sites `2j+11, 2j+12` first become `01` after two more ticks for
a positive count or the tabulated delay at zero. They stay `01` forever.
This movement occurs in the physical row itself.

## What the initializer knows

On rays moving east one site per tick, a new cell is its old value XOR
the OR of the two cells immediately east. The two receiver histories
before U are known from the local pair alone. Moving one ray west at a
time, the encoder solves for the required initial value using the
prescribed terminal value. The terminal prefix at sites 1 through P−1 is

    1000111010 (001010)^(2m) 0010101101000

The final cell P is left open. There is no condition on the next two
cells. The physical write supplies b and the remaining eastern suffix
becomes payload. The inverse gate bounds the initial western patch at
`1−4U`. With optional padding w, the easternmost high is at
`P−U+2U+12w+13`.

For general receiver `A,B` and first nonempty command `C,D` the
write is `A XOR (B OR C)`. Place two sparse highs at addresses a and b
to use `C=[a≤b]`. The first spacing then needs `k=1+min(a,b)`.
Both highs fit if `max(a,b)<k+w`. The western encoder uses k, m and
the receiver pair. It can omit both the order of the addresses and
all later command data. It does require the first distance in advance.

## Retention and limits

After the write the reversible word keeps growing and executes its
recurring `0010` operation at unbounded depths. Given the current
normalized word and fixed padding w, an external inverse recovers the
entire starting row, k, m and the elapsed time since the write. It
searches back to the ten-bit gate, counts the repeated blocks and
uses the length to obtain k. A blank-ended inverse then reconstructs
the patch. The search takes one inverse step per elapsed tick followed
by U further steps for the initial patch.

The result joins two arbitrarily long operations with a data-dependent
physical exit. The downstream counter was prepared before launch.
An autonomous way to renew this interface indefinitely or read the
remaining input as general writable memory is still needed.

## Verification

[Program](../../../Rule30/CouplerStripeSpliceProgram.lean) proves the
general prefix encoder. [Transfer](../../../Rule30/CouplerStripeSpliceTransfer.lean)
proves the complete handoff. [Path](../../../Rule30/CouplerStripeSplicePath.lean)
proves uninterrupted propagation for arbitrary payloads.
[Result](../../../Rule30/CouplerStripeSpliceResult.lean) includes the
single-cell experiment. [Observe](../../../Rule30/CouplerStripeSpliceObserve.lean)
includes the comparison and physical readback theorems.

    lake build Rule30.CouplerStripeSpliceObserve
    make orbit_fast
    python3 -m unittest tests.python.coupler.test_coupler_stripe_splice
    python3 -m research.coupler.stripe_splice.coupler_stripe_splice 19 31 --suffix 321

The independent encoder packs time into integer columns and uses suffix
XOR. The forward runner only samples windows. The example toggles cell
514, writes site 396 on tick 122 and follows the result for 192 ticks.
The tests compare the reference and native runners, cover all twelve
receiver and active command pairs, and reconstruct later words back
to their original rows.
