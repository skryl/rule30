# A qualified Queue head selects the next Field data read

At a chosen cyclic tag launch the real moving Queue tap feeds
three [Field gates](../crest_tempo_field/README.md). Fifteen
ordinary ticks later a single cell is one exactly on a phase match
with a one at the head. This generated result changes which physical
data cells can affect the stationary alarm. Watch **0011 at −2
through 1 on every tick**. All programs use the same alarm, opening
word and periodic tails.

[FieldTap.firstPass](../../../Rule30/CompassBellCrestTempoFieldTapPath.lean)
works with any cyclic table, designated phase and input. Choose how
many original symbols to consume, capped at the input length. At
the cap the tested tape consists entirely of generated symbols.
Even a wrong-phase test retains the actual computation. The same
calibrated clock gives every earlier and later legal move, including
all writes on infinite executions.

**One test is prepared.** For the initial pass the opening time uses
the consumed prefix and the remaining length as in
[Focus](../../compass_queue/flare_focus/README.md). For a later generation the
general theorem requires its launch time. The encoder solves a
western preimage against the history of the two lowest retained
rays. It can examine input-dependent bits during that computation.
No observer supplies a signal to the evolving row. There is no
search for the first marked command at an unknown time.

## Three ordinary rounds

Let T be the physical launch tick, j = 2655 + 104T and H the Boolean
answer to the selected source test. The actual Queue tap is j+13
at T. Every ray from that tap eastward is retained at every tick.
A one at the tap represents a high head when the clock polarity is
one. A low tap represents a high head for polarity zero.

An eleven-cell field beginning at j+2 holds the following numbers
in increasing bit order. Each row changes just one phase cell.

| Clock polarity | Phase enabled | Wrong phase | Phase site |
| --- | ---: | ---: | --- |
| One | 146 | 402 | j+10 |
| Zero | 770 | 1794 | j+12 |

The nine cells just below j+2 carry the usual packet 282. The
western stock restores the packet two more times. The launch
theorem requires nothing from the rays above the actual tap.

| Tick | Physical cells |
| --- | --- |
| T+7 | Sites j through j+2 hold 101 |
| T+8 | Seven sites from j+1 hold 30 on a hit and 94 on a miss |
| T+15 | Site j holds H |
| T+16 | Site j+1 holds the complement of H |
| T+24 | The seventeen sites below j hold 721 and site j holds the complement of H |

The seven-bit words differ at j+7 alone. The control at j+2 enables
the use of this bit by the next round. The terminal word 721
connects to [Flare Key](../../compass_queue/flare_switch/README.md). The first
alarm on a hit is at 315 + 209(T + 24). Every tick is silent on a
miss, including all subsequent generations.

## Counterfactual tests

Use independent copies. No edit occurs in the ordinary trajectory.

* At T change only the phase cell. This switches phase permission
  without altering the Queue tap. Changing the tap instead switches
  only its raw value. [Swap](../../../Rule30/CompassBellCrestTempoFieldTapSwap.lean)
  identifies both choices with ordinary rows. For the raw bit
  comparison use opposite original bits after the same consumed
  prefix and before the same remaining suffix.
* Flip j+1 at T+7. Only j+2 differs on the next row. The new
  control prevents the second round from using j+7. A toggle of
  j+7 on the original copy reverses the second result. The same
  toggle after the first pulse edit has no effect on that result.
  The first pulse edit alone reverses the final alarm.
* Flip the qualified head at j on T+15. On the next row only j+1
  changes. [Read](../../../Rule30/CompassBellCrestTempoFieldTapRead.lean)
  proves the following stationary outcomes. In particular, site
  j+3 goes from always effective to always ineffective.

| Data edit at T+16 | Ordinary pulse | Qualified head flipped |
| --- | --- | --- |
| None | H | Silent |
| j+2 | Silent | H |
| j+3 | Complement of H | Silent |

## Replay

    python3 -m research compass_bell_crest_tempo_field_tap 1 --count 1 --mark 1 --diagnostic
    python3 -m research compass_bell_crest_tempo_field_tap 1 --count 1 --mark 2 --diagnostic

The sample table writes a one at phase zero and nothing in phases
one and two. On input 1 it reaches its generated one at tick 98.
The raw tap is site 12860. The phase cell is 12859. With phase one
designated, the qualified head is high at site 12847 on tick 113
and the first alarm is at 25813. With phase two designated the
launch and the Queue are unchanged, the qualified head is low
and the alarm stays silent.

The replay checks the actual prior launches and gate cells, then
the detector through eleven ticks beyond the possible report.
Lean proves the infinite negative cases. Import
`Rule30.CompassBellCrestTempoFieldTapRead` for the full development.
