# The eight-phase command clock reaches an auxiliary listener at zero

When a new [Stack](../stack/README.md) position takes control, send one
pulse east at **one site every six ticks**. The listener at site zero
can ignore the current phase, queue length and head bit. The ordinary
[command clock test](../clock/README.md) on this single pulse stream
recognizes exactly the halting inputs of the fixed eight-rule Twin
interpreter. On the nonerasing latch versions it also gives the
recurring test.

**The pulses are auxiliary.** The underlying Rule 30 row is the
unaltered [Stripe](../stripe/README.md) orbit. The [Toggle](../toggle/README.md)
sender, Stack receiver, pulse line and timing test use extra state.
The test reads the line at zero, not the underlying binary cell.

## Source and transport

As in Toggle, let L be the initial octal encoding, A the launch age
of command k and F = 8ᵏ. The raw sweep at age A has its first low
at the moving depth of rank 3k. At that interruption the Toggle cell
takes the previous value of its local toggle. The
[contact theorem](../../../Rule30/TrackChorusOrigin.lean) identifies that value
with the literal [Prism](../prism/README.md) head bit on the later A+F
trial. This is a value identity. Toggle never needs the later reading.

The selected packet arrives at −L at generation 2A+1. It passes
through k permanent dividers, one site per tick, to open the current
position at −L−k. This is an ordinary opening event in Stack. The
[emission proof](../../../Rule30/TrackChorusSupply.lean) includes the first
empty visit and excludes later ones.

Each site of the extra eastbound line stores six consecutive pulse
bits. Shift the oldest into the eastern neighbor, OR with the new
local pulse and update the history. [Relay](../../../Rule30/TrackChorusRelay.lean)
proves the simultaneous update for arbitrary pulse traffic. In this
application every command yields a different arrival at site zero.

```
Opening       2A + 1 + k
Return delay  6(L+k)
Arrival       2A + 7k + 6L + 1
```

The [spacing](../../../Rule30/TrackChorusGap.lean) between arrivals is twice
the difference in launch ages plus seven. Testing residues 0, 1, 2
and 4 modulo seven gives exactly the decisions of the earlier
Walker on its own standard Queue encoding. Doubling permutes these
residues. Walker's additional 21F ticks disappear modulo seven,
and its panel factor is a power of two.

## Halting and recurrence

The [listener](../../../Rule30/TrackChorusListen.lean) waits for consecutive
pulses without being given their dates. Mark a gap if it passes the
residue test. Report when the current gap and the gaps ten and twenty
positions earlier are all marked.

* [Twin](../../../Rule30/TrackChorusLatch.lean) gives an external alarm iff
  the simulated two-counter machine halts, for every program and
  starting configuration. The [proof](../../../Rule30/TrackChorusMarks.lean)
  uses the guaranteed three gaps before exhaustion. It requires
  no observations beyond the final empty visit.
* For the nonerasing [latch](../../double_relay_bobbin_track/latch/README.md)
  the same test recognizes halting after every later start. On
  halting inputs its matches eventually occur every forty commands.
  On nonhalting inputs no matches occur. Both the Script and Fixed
  eight-rule compilers are covered.

The [Carillon interface](../../../Rule30/TrackChorusResult.lean) gets precisely
its required sequence of marked gaps. Supplied in command order to
[Carillon](../../copper/carillon/README.md), these marks give the stationary
Rule 30 alarm there, including the 530,800-tick recurrence. Carillon
runs on a separate row with the mark sequence encoded in its field.
The theorem supplies neither an online connection to that row nor an
eventually periodic installation of every such sequence.

Lean verifies the sender and relay updates and the intervening Stack
event protocol. The Python replay is independently tested.

## Replay

```sh
make orbit_fast
python -m research track_chorus
python -m unittest discover -s tests -p 'test_track_chorus.py'
lake build Rule30.TrackChorusResult
```

The literal examples evolve the packed sender, one-tick Stack receiver
and six-tick relay. Independent AVX or scalar samples check the raw
orbit. On `01` with rules `0`, `10`, site zero receives pulses at
419, 432, 5319, 38222, 41301 and 65884. The third corresponds to a
generated head. A six-pulse trace is too short for the timing test.

The eight-phase examples use symbolic dates because the literal
alternating patch is enormous. With payload `00100` and word `00000`
the original Track example confirms at pulses 171, 181 and 191
before exhaustion at 200. Word `00100` gives no confirmation through
360. The latch example with payload `010` and word `00000` confirms
at pulses 211, 221, 261, 301 and 341. The tests compare every gap
decision independently against the earlier clock.
