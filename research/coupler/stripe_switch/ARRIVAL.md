# A race between four independent commands

Four senders each choose an arbitrary nonnegative count and a data
bit. The smallest count wins. Equal counts favor the first sender
in the table. At one **fixed station**, the winning command acts
on the winning bit. Waiting for the word requires no knowledge of
the counts. The winner is determined by physical propagation.

| Sender | Command bits | Operation on q | Slot for count a |
|---|---|---|---:|
| 0 | 00 | Hold q | 4a |
| 1 | 01 | Set to 1 | 4a+1 |
| 2 | 10 | Invert q | 4a+2 |
| 3 | 11 | Clear to 0 | 4a+3 |

Each sender chooses its packet from a fixed pair using its own
bit. The four slots are disjoint even for equal counts. No sender
needs to know any other offer. In particular all four data bits
can be the same freely chosen q. The counts then select which
of the four unary functions is applied to q.

## Read only the first word

At every tick read sites −324 through −312 in increasing order.
Wait for the first of these eight literal words.

| Command | q = 0 | q = 1 |
|---|---|---|
| Hold | `0000000000110` | `1001011000110` |
| Set | `1010000000101` | `0011000110110` |
| Invert | `0100001001010` | `0101011001000` |
| Clear | `1110001000011` | `1111000011000` |

At that very tick the two command bits u and v are at sites
−323 and −322. The old target q is at −321. The three are the
actual input neighborhood of the next write.

| Relative tick | −323 | −322 | −321 |
|---:|---|---|---|
| 0 | u | v | q |
| 1 | | u XOR (v OR q) | |
| 2 | | | u |

The first output is the requested operation. The last output
returns the first command bit to the old target site. It is the
result of a second operation using the newly written cells.

For arbitrary streams of occupied and empty slots, a word occurs
somewhere in space and time **if and only if at least one packet
is present**. The first word at this station is guaranteed to
come from the earliest occupied slot. Later occurrences need
not correspond to later packets.

## Construct the initial row

Use the [same 980-cell periodic exterior](README.md) on both
sides. The [packet table](coupler_stripe_switch_arrival.py)
contains eight constant 249-bit words, padded with zeros on the
high end. For sender i, data q and slot n, look up entry 2i+q.
Its two fields are a shift D, either 0 or 280, and a literal
word. Overwrite exactly 249 sites starting at

```text
980n + 140 + D
```

in low-bit-first order. There are no other interventions. The
[Lean codebook proof](../../../Rule30/CouplerStripeSwitchArrivalBook.lean)
checks the literals. The two alignments are obtained from the
[recurrent gate](TRIPLE.md) at phases zero and four. On this
background a translation by 280 moving sites supplies exactly
that phase change.

If slot n wins, its arrival tick is 980n + 604 + D. The station
only needs the thirteen-site word. The formula describes the
orbit and is useful for verification. The same computation repeats
every fourteen ticks on rays moving west. The opposite operand
is exercised four or ten ticks after the first contact, on the
same moving target.

## Why the detector works

1. The blank exterior translates by 561 sites each tick. This is
   relatively prime to 980. A check of all 980 dates at one
   station therefore excludes all eight words everywhere on the
   unmodified exterior.
2. In ray coordinates j labels site j−t. Rule 30 in this frame
   uses only the old values on j−2, j−1 and j. Earlier empty
   slots give the unmodified western exterior of the first
   packet. Later slots cannot alter the entire leading prefix
   through its gate.
3. The first packet's relevant prefix has settled by the time
   it reaches the stationary window. The
   [window check](../../../Rule30/CouplerStripeSwitchArrivalWords.lean)
   handles all 153 possible starting positions from the first
   overlap through the command, for both alignments of all four
   commands. Only the last position passes.
4. At the contact, the [actual three-cell update](../../../Rule30/CouplerStripeSwitchArrivalApply.lean)
   computes the result. Every positive rank of the [subsequent
   controllers](TOWER.md) also retains the winning command in
   its target history. The [higher-rank proof](../../../Rule30/CouplerStripeSwitchArrivalCarry.lean)
   compares arbitrary sampling phases. One period of changes
   suffices to distinguish different commands. It does not claim
   that the phase-independent history also preserves q.

The Lean namespace is `Rule30.WriteChain.Switch.Arrival`.
Key endpoints are [Race.independent and Race.priority](../../../Rule30/CouplerStripeSwitchArrivalRace.lean),
[Race.delivered and independentOperand](../../../Rule30/CouplerStripeSwitchArrivalResult.lean),
[anywhere](../../../Rule30/CouplerStripeSwitchArrivalAcross.lean)
and [selectedCommand](../../../Rule30/CouplerStripeSwitchArrivalBook.lean).

## Replay

```sh
lake build Rule30.CouplerStripeSwitchArrivalBook
make orbit_fast
python3 -m unittest tests.python.coupler.test_coupler_stripe_switch_arrival
python3 -m research.coupler.stripe_switch.coupler_stripe_switch_arrival 2 3 1 1 --data 0110
```

In this example invert and clear tie at count one. Invert wins.
The station first sees its word at tick 6484, outputs zero at
tick 6485 and writes one at tick 6486.

This gives an exact detector for packet presence and a first
command with an independent operand. A general mechanism to
clear the winner, accept another independent packet and repeat
on the same orbit is open. The detector does not yet recognize
the halt of an arbitrary program.
