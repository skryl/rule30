# A recurring conditional write at every depth

Choose three bits A, B, D and any nonnegative integer N. A finite
patch on blank backgrounds implements the simultaneous update

    A′ = NOT A
    B′ = B XOR NOT A
    D′ = D XOR (NOT A OR B)
    N′ = N + D

every 128 ticks. Both commands occur on every trajectory. At each
depth a crossing writes a bit, uses the result to decide whether
to increment an entire suffix, and reads it back on the next visit.
The next address supplies a second working bit. A fixed sampling
delay for that address makes **both the conditional write and its
reuse literal cell readings**, even for widely separated addresses.

## Follow a write

The controller occupies rays 13 through 37. Ray j denotes physical
site j+t at tick t. Write Y = ⌊N/4⌋. A launch with D = 1 and N ending
in binary 11 increments Y. Use these launches to count visits.

For the base word `42fe01`, the first three Y addresses are rays
8, 6, 4. At address 1 take one visit every 2,048 ticks. Read
the source on ray 6 and its new value b five ticks later, then
read the next address on ray 4 at its usual phase. The delay for
this particular target is zero. Let c denote its reading and
U = ⌊Y/8⌋ the complete higher quotient.

| Tick from base | Source | Write b | Target c | Next target | U before | U after |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2,048 | 1 | 0 | 1 | 1 | 0 | 0 |
| 4,096 | 0 | 1 | 1 | 0 | 0 | 0 |
| 6,144 | 1 | 0 | 0 | 0 | 0 | 0 |
| 8,192 | 0 | 1 | 0 | 1 | 0 | 1 |
| 10,240 | 1 | 0 | 1 | 1 | 1 | 1 |

At tick 8,197 the source writes 1. The target writes 1 at tick
8,198. That bit is itself the command for the following level on
the same scan. Both outputs control the higher increment. A separate
diagnostic can flip the source at its crossing. This reverses the
decision to stop or pass on the next visit.

## How the word is loaded

Set E and H to the complements of the two low bits of N, E first.
With C = H XOR (E AND NOT A AND (B XOR D)), put this word at ray
13, low bit first, zero beyond its high end.

    4 × (0x42fe00 + 24A + 4B + D) + 2E + C

The current values of A, B, D, E, C are literal on rays 19, 17, 15,
14, 13. One tick writes E XOR D to ray 14. The same result is the
E input at the next launch. The 128-tick update of all 25 sites
works with arbitrary cells to their left.

To encode the complete row, run the **finite controller** forward
w steps to the first outgoing carry, including the present step if
applicable. This takes 0 through 7 steps. The code there is one of
`42fe01`, `42fe05`, `42fe19`, `42fe1d` starting at ray 15.
Use that base word on an otherwise blank line. Take its moving
frame after 128 × (8Y + 8 − w) ticks as the initial configuration.
The resulting patch ends at ray 37. Each launch advances the
whole infinite encoding exactly. No reset or patch replacement
occurs during execution.

For address i take P = 1,024 × 2ⁱ. Find the rightmost difference
between the base row and its frame P ticks later. Call that ray
rᵢ. This is an effective finite search. The rays strictly decrease,
and at every controller phase the first m readings recover Y modulo
2ᵐ. The decoder needs the current row and desired precision only.
All high bits survive a hold in these coordinates. They can change
in raw form between visits.

## Coupled levels

At an outgoing carry the [nearest-one scan](../../watch_head/contact/README.md)
reaches address i exactly when Y + 1 = 2ⁱk. Write

    k = 4U + 2(1−c) + b + 1.

All choices of b, c and U occur in one trajectory. The visit reads
1−b on rᵢ and writes b at the crossing. Read c on rᵢ₊₁ at a delay
of zero if the reference base row has 1 there after P ticks, and
at a delay of P otherwise. This calibration is fixed for all visits.

* If b = 1 the same scan reads c and writes c XOR b on rᵢ₊₁.
* If b = 0 it stops at rᵢ. The next visit reads the retained c at
  the next address.
* U increments exactly when b and the newly written c XOR b are
  both 1. Otherwise the entire quotient survives.

At the next visit, P ticks later, the new triple is

    (NOT b, c XOR b, U + (b AND (c XOR b))).

This identity holds for the full encoding. The higher and lower
descriptions use exactly the same row. A long scan can overlap
shorter ones. A delayed target reading can coincide with the next
launch. The scans and decisions need no external clock input.

## Expressiveness and limits

Take A, B, D and then r₀, r₁, … as the raw program word. At the
128-tick clock its update depends only on the base word. With a
fixed context on other lower bits, any two earlier positions can
control an AND toggle up to signs on any higher position, by the
[lag theorem](../lag/README.md). Every combination recurs. Unread
spacers may differ between these assignments.

The top command train has period eight. No lower write can return
to a ray farther right. The suffix operations realize the carries
of a single rank. A new program chosen by the higher data and a
general halting condition remain open.

## Verification

Import [TransitRippleFixed](../../../Rule30/TransitRippleFixed.lean).
In `Rule30.Transit.Ripple`, see `State.forever`, `State.every`,
`State.suffix`, `State.select`, `State.reuse`, `load.compute`,
`load.returns`, `load.handoff`, `State.transfer`, `State.gate` and
`State.instruction`. The Python checks include all 32 headers,
whole-row examples, and native probes and writes on all four bases.

    make orbit_fast
    python3 -m research transit_ripple
    python3 -m unittest discover -s tests -p 'test_transit_ripple.py'
