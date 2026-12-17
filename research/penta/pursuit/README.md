# Memory needed to follow two actual Queue heads

[Glint](../splice_glint/README.md) follows an indefinitely changing
register with a five-cell window and no clock. On a literal Queue
board, following even the first two designated head contacts at
their actual dates costs almost two bits of memory per input bit.
This holds even for an observer that can see arbitrarily far east.

## The model

At tick t write the cursor's physical site as t + z(t). Its relative
position z never increases. Thus it can move east at speed one, wait,
or jump arbitrarily far west. It has N states. The same state, relative
position and raw suffix beginning R cells west of the cursor must give
the same next state, next relative position and output bit. These are
the only consistency requirements in
[Cursor](../../../Rule30/PentaPursuitLock.lean). In particular the transition
may depend on the entire installation and may use the relative
position as an integer. An independent absolute clock would fall
outside this model.

Let w be the input bits, p the literal board's header, and W the
length of `Queue.data p`. The active program q in the Queue head
schedule may differ from p. Suppose that

* N ≤ 2^M and max(0, z(0)) + D + 5 ≤ 2^B.
* At the actual head dates of commands n and m the cursor is within
  D cells of their respective head sites. Commands start at zero.
* The commands satisfy 3n + 2D < 3m.

Then [Pursuit.bits](../../../Rule30/PentaPursuitCross.lean) gives

```text
2 |w| < M + B + 6n + D + R + W + 9.
```

For exact contact take D = 0 and any m > n. The lower bound is
strongest near the start. For fixed resources, reaching two heads
requires skipping roughly the first third of the input commands.

## Why the observer gets stuck

The panel clock P equals 2^(|w|+W+5). Strictly east of tap r the
entire row in coordinates relative to the east light front repeats
every P·2^r ticks from tick one.
[The suffix proof](../../../Rule30/PentaPursuitBand.lean) uses tap rank
r + D + R + 1 to include the observer's whole view whenever it is
still at or east of tap r minus D.

Suppose two samples at this clock phase have matching relative
positions and states. Monotonicity forces every intervening position
to be the same. The repeating views force the next state and position
to match again. By induction the cursor stays on that one ray forever,
and every later output has already occurred.

The opening date is 1 + P·(body(w)+1), where the octal digits of
body(w) are 4 or 6. [The count](../../../Rule30/PentaPursuitCost.lean) compares
the number of whole clock periods before opening with the number
of possible relative positions times N. At head rank r = 3n+1,
if the displayed inequality fails, [Pursuit.split](../../../Rule30/PentaPursuitCross.lean)
leaves just two possibilities from opening onward. Either the observer
has fallen too far west for the first visit, or it is stuck on one
ray. The later head lies strictly west of that ray in relative
coordinates.

## Application to Pulse

[Pursuit.required and instances](../../../Rule30/PentaPursuitPulse.lean)
apply this to consecutive calendar contacts j and j+1, substituting
n = `Pulse.tick j`. For every fixed j and resource bounds, the same
small counter program has both a terminating and a nonterminating
input for which no such cursor visits both contacts. A large second
counter ensures a long physical input. These contacts may fall in
the initial low reports.

This limits direct visits on the specified orbit. It leaves open
indirect delivery to a stationary detector, skipping an input-dependent
initial segment, several interacting observers, and other physical
encodings. It also allows externally timed observation as in the
calendar theorems. [Pulse Escape](../pulse_escape/README.md) treats a
different constraint on paths that are slower than the east light
front.
