# Repeated stopping signal from the script interpreter

One fixed eight-appendant program produces no pulse on any nonhalting
two-counter input and arbitrarily many pulses on every halting input.
**The cyclic-tag computation stays live on both branches.** A reader
processes the phases of high commands, or equivalently a single Rule 30
cell at each authenticated opening of the moving Queue observer.

`Rule30.DoubleRelayBobbinScriptLatch` covers the 18-label interpreter.
`Rule30.DoubleRelayBobbinScriptLatchBoot` covers the 39-label
[compact input loader](../bobbin_script_boot/README.md).
This construction changes the controller's stop action. The
nonerasing selector in `DoubleRelayBobbinTrackLatch` uses a separate
construction.

## A persistent control state

The [script controller](../bobbin_script_deck/README.md) has exactly
one separator or pending report. Change every cell at a stopping label
to a broadcast cell, mark the separator, and rewrite each cell unchanged.
At other labels use exactly the original table. The stopping tape now
persists with one true broadcast forever.

For the 18-label table, a controller round requires either 15 or 16
binary sweeps. Only a true broadcast needs 16. During normal execution
any broadcast is followed by a plain instruction. In particular two
successive 16-sweep blocks imply the persistent stopping state. After
stopping, every block has length 16. The compact loader uses 16 and
17 sweeps under the same rule.

## How the reader finds the blocks

The phase starts at zero and advances modulo eight at every cyclic-tag
command. On low commands the reader only advances this phase. A binary
sweep has two nonempty regions of high commands.

* In the input region, all highs have phases 0 or 1 for a halving
  sweep, or phases 4 or 5 for a substitution sweep.
* In the middle region, all highs have phases 2, 3, 6 or 7. Any such
  high clears the input-region flag.

On the first high of an input region set the flag and process one
sweep. Ignore subsequent highs in that region. Count halving sweeps,
saturating at 16. A substitution sweep compares that count with 15,
resets the count, and remembers whether the comparison succeeded. It
emits a pulse if both this and the previous comparison succeeded.

Thus the 18-label reader needs two booleans and a number from 0 to 16,
plus phase if it is not supplied. An auxiliary output tally never
influences the transitions. The 39-label reader increases the threshold
and saturation point by one. The reader receives no controller labels,
generation boundaries, sweep lengths or simulated counter values.

`Script.Latch.cycle` proves the grouping at the raw command level.
`progress` computes its effect over an authentic controller transition.
`detects` proves both the one-pulse and unbounded-pulse equivalences,
including all intermediate command indices. The source runs forever
and `openings` gives an opening for every command. `moving`,
`recurring`, `inhibited` and `pulses` transfer these conclusions to
the installed Rule 30 orbit. `pulses` gives a fresh low contact later
than any prescribed ordinary time on the halting branch.

The observation still follows the moving Queue and requires
authenticated openings. The finite state bound applies to the
additional reader only. This result leaves identification of the
openings at a fixed local station unresolved.

## Replay

```sh
python3 -m research double_relay_bobbin_script_latch --passes 8
python3 -m research double_relay_bobbin_script_latch --compact --passes 14
python3 -m research double_relay_bobbin_script_latch --fork stop --passes 67
python3 -m research double_relay_bobbin_script_latch --fork grow --passes 67
python3 -B -m unittest discover -s tests -p test_double_relay_bobbin_script_latch.py
```

The default halt-program replay gives sweep counts
`15,16,15,16,16,16,16,16` with pulses on rounds 5 through 8. The
compact loader first fires at round 11. On the two equal-length fork
inputs, the stop program first fires on round 64 and then fires on
each subsequent round. The grow program remains quiet.

The packed replay follows the binary tape and records exact command
positions without expanding the repeated payloads. The tests also
feed a literal sequence of ordinary cyclic-tag pops from a small
all-low binary input to the reader and compare its pulse time to the
compressed calculation.
