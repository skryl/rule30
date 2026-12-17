# A limit on fixed-head reads under the eleven-tick clock

The [Triplet queue](../triplet/README.md) has a fixed head at site
23. Replacing its [length flags](../triplet_limit/README.md) is only
part of the scaling problem. **No reader looking at sites 1 through
23 once every eleven ticks can recover one arbitrary input bit per
command while this particular oscillator stays quiet.** The reader may
use all 23 cells and the command number. The initial encoding may
choose any amount of supporting data farther east.

This statement assumes the armed entrance, including six prescribed
cells, and the usual western field. Command zero occurs at tick zero.
Quiet means that the physical word `11101` has yet to appear at site
3. This is a bound for those specific choices. It leaves slower reads,
other sites or sampling phases, moving queues and universality open.

## A seven-command obstruction

Suppose the alarm stays absent through tick 1,825. At commands 80
through 86, record the 23 sites at each command. There are at most
**111** possible sequences of seven such snapshots. Even a function
of the entire seven snapshots cannot distinguish all 128 seven-bit
words. Adjacent commands in this interval also cannot both have a
zero at site 23.

For any cyclic tag program, take 166 input bits. Put an arbitrary
seven-bit word at positions 80 through 86, counting from zero, with
zeroes everywhere else. Each command removes one bit and puts any
new bits at the back. The first 166 reads must therefore reproduce
the initial tape, regardless of the program's appendants. A correct
machine must stay quiet through these 166 commands. Two different
words must present identical 23-cell readings over the seven commands
where their bits differ. That contradicts any command-by-command
decoder, even one that uses a different function at each command.

The [Lean corollary](../../../Rule30/QuickStopAperture.lean) proves this for
every cyclic tag table. It covers both a stationary single site and
a read head that moves among these sites on a fixed schedule. A reader
that uses earlier snapshots to build private memory falls outside
this result.

## How the bound is verified

1. The [entrance](../../../Rule30/QuickStopApertureBase.lean) follows the
   actual orbit of an armed row. While the alarm remains absent,
   site 0 supplies the known clock. At each tick the finite graph
   allows either value just beyond the known strip.
2. [Widening](../../../Rule30/QuickStopAperturePath.lean) retains one more
   eastern site. Its next bit must agree with both Rule 30 and the
   previous graph. Vertices with no possible predecessor can occur
   only near the start. Vertices with no possible successor can
   occur only near the end. [Ranks](../../../Rule30/QuickStopApertureRank.lean)
   certify these distances. This argument works on finite intervals.
3. The [22 widenings](../../../Rule30/QuickStopApertureScan.lean) through
   site 33 leave 4,879 vertices after reserving 878 ticks at each
   end. Those margins fit around commands 80 through 86. Projection
   back to sites 1 through 23 gives only eleven possible visible
   words in the interior.
4. The [transition labels](../../../Rule30/QuickStopApertureLabels.lean)
   split one of the eleven words to track a forbidden triple.
   After merging equal visible words, the [counts](../../../Rule30/QuickStopApertureCount.lean)
   for one through seven snapshots are 11, 13, 18, 25, 40, 64 and 111.
   These are upper bounds. Some paths in the finite graph could be
   impossible on the infinite line.
5. The [collision theorem](../../../Rule30/QuickStopApertureWindow.lean)
   applies even if each input uses a different interior start time.
   A pigeonhole argument gives the cyclic tag obstruction above.

## Reproduce

```sh
lake build Rule30.QuickStopAperture
python -m research quick_stop_aperture
make orbit_fast
python -m unittest discover -s tests -p test_quick_stop_aperture.py -v
```

The [generator](quick_stop_aperture.py) prints the data for each
checked module with `--block 0` through `--block 6` and the projection
with `--colors`. Tests independently check ranks, regenerate the
tables and compare exact orbits for a live Triplet run and a delayed
alarm. The external analysis does not supply any input during execution.
