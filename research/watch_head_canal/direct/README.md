# A later live tap from a one-cell input

`Rule30.WatchHeadCanalDirectLive` collects the results under
`Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct`.
Both examples use a fixed patch and a period-two moving Queue.
The observer still takes the launch age and the two field lengths.
The physical alarm reads 01 on absolute sites zero and one every
ordinary tick. It has no clock input.

## A shared earlier append

The `prior` program is `(0,10)`, with phase one marked. Tapes
10 and 11 differ at just site 3740 in the initial row. Both
consume the leading one and append a zero, then reach 00 or
10 at tick 514. Their second head is the literal bit at site
4254, the address-four tap on that tick.

On 11, the physical alarm first fires at tick 13856. Suppressing
just the tap at tick 514 prevents every alarm. On 10, even forcing
the same site high at that same tick cannot cause an alarm.
For both histories, `common` proves the exact response to setting
the tap to v at tick 514. An alarm follows iff the input bit and
v are both high. The late tap is necessary on the positive history.
The histories have already diverged lower down by that tick.

## A generated mark

The `child` program is `(1,00)`, again with phase one marked.
The one-letter tapes 0 and 1 differ initially at site 963 only.
The cell is the complement of the letter. On 1 the first command
writes a one and that generated one becomes the marked head at
tick 98, site 1056. Its suppression at that instant prevents the
first alarm at tick 3378 and all later alarms. On 0 the source
has already emptied. The same physical cell is high at tick 98,
yet the receiver stays silent whatever value is set there.

## Checks and scope

`single`, `firstMove`, `sampled`, `signal`, `edit`, and `output`
connect the literal cells, moving commands, source mark and
physical alarm. `first` and `never` cover every extra separation n.
The sites shift east by 41n and the alarm gains 129n ticks. For
n at most 198 in the first pair or 10 in the second, it lies
strictly inside the marked command.

Run `python -m research watch_head_canal_direct --diagnostic` for ordinary
replays and separate single-site diagnostic runs. The driver
reconstructs each common patch by inverting one fixed target row,
independently of the input. Lean checks the explicit patches by
forward evolution alone. The patches prepare one possible late
command at a fixed time. The negative result uses a permanent
lock farther west. A recurring reader of successive commands
remains open.
