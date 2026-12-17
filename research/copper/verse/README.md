# A stationary verdict on compiled counter inputs

The eight-phase Script interpreter runs [Mirror](../../../Rule30/DoubleRelayBobbinTrackMirrorCounter.lean),
a four-instruction counter program. It decrements X and Y in alternation.
If X is exhausted first the program halts. If Y is exhausted first it
enters an infinite loop incrementing Y.

Choose any two counter values a < b. Install one geometry for the two
orders. The only input to the encoder after this choice is the usual
compiled Script tape, either (a, b) or (b, a). Both tapes have the same
length. The decoder can monitor a **single stationary column** forever,
comparing each bit with the bit thirteen ticks earlier. It misses its first
beat precisely on the halting input. Equivalently, the ordinary spatial
word `01` appears at cells 0 and 1 exactly on that input.

## Which computation reaches the station?

The first seek sweep reads the bank of X and Y letters. The two initial
banks both begin with 2^a X letters. The next letter is Y on (a, b) and X
on (b, a). In the even lane, each such letter generates a shadow of the
letter held by the seek instruction. The shadow of a held Y puts a high
at an address where the held X contributes a low.

[The phase-five projection](../../../Rule30/CopperVerseRank.lean) works for any
payload. Write the initial binary length as 2^h n with n odd. Projection
digit i is bit 2^(h+1) + 2^(h+2)i of that binary word. It becomes a
literal cyclic-tag head at phase five and command

```text
K = 40 (2^h − 1) n + 20 n + 8 (2i + 1) + 1.
```

[The actual Script layout](../../../Rule30/CopperVerseLane.lean) fixes h = 13
and takes i from the first unmatched record and the held Y address.
For (0, 1) and (1, 0), the binary word has 914,846,687,232 bits.
Index 786,496 is tested at command 36,591,646,560,805. The high branch
appends the 103,080,787,972-bit phase-five rule. The low branch appends
nothing. By then the initial eight-bit records have all been consumed.

## From a moving bit to a stationary report

Every launch up to K exposes its actual head as a Rule 30 bit. At every
command, including after K, the [moving interpretation](../../../Rule30/CopperVerseWire.lean)
has a unique tape, command index and next duration. The two orders share
one contact date. A bound on current tape length from program width and
input age places it strictly after both launches. It can be much later
than the end of command K.

[Calibration](../../../Rule30/CopperVerseCalibrate.lean) uses the two initial ages
and a reference trace of rank K+1. Let d be the absolute difference
between the ages. Multiplying d by a suitable power of two gives an odd
multiple of the rank's antiperiod. Bisection finds a time at which the
trace and its shift by d have the required opposite polarities. This
calculation is done before installation and uses no cyclic-tag run.

On each board the selected head and the later receiver input lie on the
same right-moving diagonal. A diagnostic flip at the head eliminates
every parse with that head and reverses the later receiver bit. A separate
flip at the receiver reverses the eventual spatial verdict. The first
diagnostic could disturb other receiver cells. Neither intervention is
part of the actual runs.

For contact at physical tick T, the runs agree through T+1 at all sites
at or west of 41. The first spatial report occurs at 259T+331 on (a, b).
The first missed beat follows one tick later. On (b, a), no report ever
occurs. [The final theorems](../../../Rule30/CopperVerseResult.lean) equate these
tests with halting and with eventual recurrence of triples of high heads
spaced ten commands apart, exactly once every forty commands.

## Scope and verification

This is one prepared observation per board. It relays a seek decision
correlated with the eventual outcome for a specified pair of counter
orders. It does not measure or wait for the recurring triples themselves.
The calibration exploits the two known initial ages. A station for an
arbitrary interpreted program, able to respond to an unknown occurrence
without a prepared command, remains open.

```sh
lake build Rule30.CopperVerseResult
python3 -m unittest discover -s tests -p test_copper_verse.py -v
```

[Independent checks](../../../tests/python/copper/test_copper_verse.py) read the genuine packed
compiler output by random access. They replay literal phase-five commands
on small Latch words, test bisection on short Rule 30 traces and evolve a
short receiver from contact. The full compiled spacetime diagrams are
too large for direct numerical replay.
