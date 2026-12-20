# A stationary bit controls repeated population tests

An instruction takes the **last bit written at site 0** and uses it to
choose between two thresholds on a new word. It returns its result to
site 0. Any number of instructions compose on one Rule 30 orbit, even
when the words have different lengths. A single bit at the start
chooses the initial state. Everything to its east can be arbitrary.

The persistent register holds one bit. The pulse delay used to count
ones can be arbitrarily large. Each instruction consumes fresh word
packets from the installed program. An unbounded store whose contents
the machine can change and read again remains open.

## Two instruction formats

For the direct instruction use a binary word of length n containing h
ones, a floor k with h ≥ k, and a unary map g. The map can copy, flip,
clear or set the state c. The next value is

    e = g(c)
    u = [h + e > k]
    c' = u XOR invert

At equality the previous register chooses the result. An excess sets
u to one. The lower bound on h protects the western program until the
comparison. The installer uses the supplied threshold and word and
does not compute h. When a new word is reached at tick 69 of an
instruction it is present as literal 828-site packets in the row.

For the **unrestricted equality instruction**, give any word w and
nonnegative integer k. Choose any unary map g and any default bit a.
The next state is g(c) if the number of ones is exactly k, and a
otherwise. This instruction has no restriction on the input population.

The [compiler](../../../Rule30/GridRevisitEquality.lean) pads w with
n ones followed by 2k zeros. It lays out one packet for each ordered
pair of positions, with a one whenever the two bits agree. These
pairwise XNORs are computed at installation. For h ones in w, the new
population is

    (n+h)² + (n+2k−h)² = 2(n+k)² + 2(h−k)².

Thus a floor of 2(n+k)² is always valid. The previous register can
affect the result precisely in the equality case. Compiling g with an
optional complement gives either default. This uses 4(n+k)² packets
and no advance count, equality test or simulated machine state.

## How a direct instruction works

[Turn](../../hidden_tile/turn/README.md) converts the old state to
a pulse at site −68 after 69 ticks. It waits 17e extra ticks before
traversing the word. Each zero costs 714 ticks and each one 731.
In coordinates moving one cell east each tick, the ray at the far
end of the word sees the standard clock until its pulse arrives.
A delay of d clock periods becomes h+d periods after the nominal
714n ticks. [Delay.add](../../../Rule30/GridRevisitThreshold.lean)
proves the addition for **any** nonnegative d.

| Relative tick | Site | Event |
| --- | ---: | --- |
| 0 | 0 | Old bit c |
| 69 | −68 | Pulse starts |
| 78 | −59 | Raw value e |
| 78 + 714n + 17k | j = −59 − 114n + 17k | Measured bit u |
| 83 + 714n + 17k | j−11 | Holly packet begins |
| 70,320 + 1,854n − 153k | 0 | New register c′ |

Sixteen sites immediately west of the measurement hold 25849 in
little-endian order. Five ticks later, a zero gives Holly value 7
and a one gives value 5. The [adapter](../../../Rule30/GridRevisitAdapter.lean)
works with every continuation east of the measured cell. Both inputs
supply identical boundary pairs to the west before the packet is
ready. An eastward [Holly flight](../../hidden_tile/holly_home/README.md)
of parameter 5763−j lands at the original site.

[At.advance and At.replace](../../../Rule30/GridRevisitStation.lean)
prove both the ordinary update and a diagnostic. In a separate copy,
replace just the measured cell u by v. The register returns with
v XOR invert and the **same entire western continuation**. Every later
command processes that changed state. The ordinary run has no edits.

## Recurrence and the alarm

* [Any valid instruction stream](../../../Rule30/GridRevisitSupply.lean)
  has one stationary execution. Each western cell is determined by a
  finite prefix of instructions. Every ultimately periodic stream has
  a [finite installation](../../../Rule30/GridRevisitPeriod.lean)
  between periodic exteriors shared by the two starting bits. The
  western period can depend on the program. There is no claim of an
  intrinsic halt event for these infinite streams.
* For **finite programs**, shift the register to a distance chosen from
  the total duration. Each return still takes place at the same site.
  Use [Turn's detector](../../hidden_tile/turn/README.md) on the final
  bit. [Finite.correct](../../../Rule30/GridRevisitAlarm.lean) proves
  that a fixed 193-cell word at sites −194 through −2 appears exactly
  once if the final bit is one and never otherwise. All ticks are
  covered. Neither the sites nor the exterior periods 2 and 26 depend
  on the program. A reader can simply watch the word. The number of
  instructions is fixed at installation.

## Replay

The [replay](grid_revisit_station.py) uses a finite preview through the
last register return. It checks the literal packet words, the values
e and u, both packet codes and the stationary outputs. The final
detector is proved in Lean and is outside this preview.

~~~sh
make orbit_fast preload_fast
python -m research.general.grid_revisit.grid_revisit_station 'I!/2/1010' N/1/100 I/2/1101
python -m research.general.grid_revisit.grid_revisit_station '=N0/1/10' '=I0/1/0'
python -m unittest discover -s tests/python/general -p test_grid_revisit_station.py -v
lake build Rule30.GridRevisitPeriod Rule30.GridRevisitEquality
~~~

The first example returns 1, 0, 1 on ticks 77,430, 153,159 and
230,589. Try `--toggle 0` to reverse the first measurement in a separate
copy. This reverses the second result. The excess on the final word
resets both copies to one. The second example flips the initial zero
on an exact count, then resets to zero on a shortfall.
