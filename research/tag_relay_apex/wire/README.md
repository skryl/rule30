# A fixed receiver with no stopping horizon

[Beam](../../forward_loom/beam/README.md) can deliver the complete
[Lamp](../lamp/README.md) row to a fixed station. The same
test on site −884 now covers **every tick of the initial approach
and every later retry**, at the cost of a different initial preparation.

Choose a nonnegative last index `N`. Put

```
w = 5542390 + 2709795*N + 147852
D = 101 · 2^(w+43)
```

The prepared source is centered at `−D`. The receiver is centered
at zero. The lead parameter `N` controls how many actual emissions
are guaranteed to have occurred before the receiver starts.
It does not truncate reception.

* [Wire.region](../../../Rule30/TagRelayApexWireRead.lean) copies the intended
  live computation to the sender for coordinates `j ≥ t − w` relative
  to the source. The first `N+1` retries, indexed from zero, are
  covered in full. `Wire.source_alarm` checks every corresponding
  column window and `Wire.payload` checks every actual emitted bit.
* [Wire.prepared](../../../Rule30/TagRelayApexWire.lean) proves exact arrival of
  the entire row at tick `D`. It also bounds the initial right edge
  by `42 − D`. The blank front and the selection table's guard exclude
  false signals across arrival.
* `Wire.all_ticks` proves that the sensor matches precisely at
  `D + 5542390 + 2709795*k` for every natural `k` on a halting input,
  with no matches on a nonhalting one. The statement covers all
  sixteen dictionary words of the `ε, ε, 011` tag machine.
* `Wire.accepts` permits an arbitrary erasure pattern at the receiving
  pin. The opening high and both highs of the tested retry must survive.
  `Wire.recurring` makes the result unbounded whenever complete copies
  continue to arrive. `Wire.reject` proves permanent silence on a live
  nonhalting input even with arbitrary substitutions at that pin.
* `Wire.real_loss` witnesses the erased high, its prior physical
  transmission, and the one changed cell. `Wire.one_loss` removes
  exactly one alarm. `Wire.recovered` and `Wire.subsequent` work on the
  ordinary Rule 30 orbit after the loss, with no further intervention.
  `Wire.already_sent` proves that all later copies through `N` were
  already emitted before that loss.

The inverse preparation depends on the starting phase and distance.
It takes no halting flag, arrival pattern, or list of future data as
input. Each seed has an ultimately periodic western exterior by
`Wire.returns` and `Wire.exterior`, with an existence bound. A common
west across different inverse seeds has not been established. For
one common encoding and source-side decision edits, use Lamp's direct
broadcast with its finite per-station guarantee. The exponential
distances are mathematical bounds. Local numerical checks exercise
the source and receiver logic without expanding these delay lines.

Build with `lake build Rule30.TagRelayApexWireRead`. The optional
local replay `python3 -m research tag_relay_apex_lamp 3 --cut` checked
6,229,208 successive raw sensor samples on the AVX-512 backend. It
observed the edited path `011 → 11 → 1 → 011 → 11 → 1 → ε` and
exactly one complete match starting at 5,542,390.
