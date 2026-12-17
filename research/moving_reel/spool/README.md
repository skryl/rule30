# A fixed pin for a Track controller pass

One finite Rule 30 installation emits the entire successor word for
any ready [Track controller](../../../Rule30/DoubleRelayBobbinTrackTypes.lean).
A reader samples the same cell on a fixed clock. It uses no tape indices,
variable offsets or running XOR. Word length is unrestricted.

For example, the [Twin counter compiler](../../double_relay_bobbin_track/twin/README.md)
begins an X decrement with `0 1 3 0 1` at zero. The pin emits
`4 5 8 6 5` and a terminator. The 8 reports zero. Starting instead with
`0 0 1 3 0 0 1` emits `4 6 5 7 4 6 5`. The 7 reports nonzero.
Broadcast is a separate pass with the new word as input.

## Routing by elapsed time

* Local steps put the replacement letters on even frames.
* Prefix steps interleave both possible replacement words of each
  input letter, with blank padding to equal lengths. A flag inserts
  one extra blank frame **before** the pair of words. Thus the even
  frames carry the branch selected by the inclusive prefix XOR.
* Broadcast puts all flag delays ahead of all paired replacements.
  A ready broadcast word has at most one flag. The same phase
  therefore selects the correct branch everywhere.
* Halt produces no replacement letters.

In every case the stream begins with the old word on odd frames and
a blank pair. This makes the input row injective. Two copies of an
extra end symbol finish the stream, so exactly one is even. The
successor is empty iff the first nonblank even frame is the end symbol.
The controller is fixed. Installation uses local letter templates for
both choices and leaves their selection to the clock.

## Physical clock

For an alphabet of size `L`, digit `L` is the end symbol. A frame has
`W = floor(log₂(L+1))+2` bits, a presence bit followed by a
least-significant-bit-first number. All zeros mean blank.
[The pulse train](../nine/README.md) delivers bit `j` of frame `i`
at site −17 for three ticks beginning at `88(Wi+j)`. Sites −2 through
1 show `0011` 22 ticks after that start iff the bit is high. Both
indices start at zero.

If each replacement has length at most `r`, at most
`B = (2r+3)n+4` frames suffice for input length `n`. Twin has `r = 2`
and `L = 9m` for `m` program labels. Both exterior backgrounds are the
same fixed period-143 wall outside `[−17−2816WB, −17]`.

## Scope and verification

[SpoolPass](../../../Rule30/MovingReelSpoolPass.lean) proves the physical step,
empty-output test, injectivity and bounds. [SpoolTwin](../../../Rule30/MovingReelSpoolTwin.lean)
applies it to every nonempty source configuration reached by Twin.
Its `fixed` equivalence quantifies over **separately supplied rows**.
This is a controller-pass experiment. It does not run Track's eight
binary appendants. The even-frame reader discards other branches and
the circuit has no automatic return of the selected word into the next
installation. A continuous Rule 30 simulation still requires that return.

Run `python3 -m research moving_reel_spool --passes 2 --full` for both separately
installed decrement passes or omit `--full` to reconstruct only the
needed light cone. The replay checks every bit, both repeats, each
four-cell report, the archive, the decoded word and the end symbol.
