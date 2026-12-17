# A computed result reaches unboundedly many new addresses

The [two-control tape](../wave_tape/README.md) can be followed on the same
orbit by a permanent sequence of copy operations. This version uses
one fixed period-2661 left background for every finite program.
After the last initialized instruction, each new destination starts
at 11 and receives the pair actually computed by that program.

```sh
python3 -m research wave_archive 11 01 00 --records --copies 4
python3 -m research wave_archive 11 01 00 --records --copies 4 --flip
python3 -m unittest discover -s tests -p test_wave_archive.py
```

Starting in 11 with the two records 01 and 00 leaves 10. At ticks
915, 930, 945 and 960 the four successive copies all read 10.
In the second experiment a single high output is flipped at tick
23, site −7. The subsequent computation uses that value. All four
copies now read 11, as does every later copy. The number of displayed
copies only sets the simulation horizon.

## Concatenation

For n initialized destination pairs the compiler adds
`2*(n%3)` individual 11 commands. Their number is even, so the repeated swaps preserve
the answer. This makes the total command count N divisible by three.
The input may be any of the live sender states 10, 01 and 11.

Each initialized instruction takes 50 ticks and moves the origin
80 rays to the left. Each copy takes 15 ticks and moves the origin
24 rays to the left. Three initialized instructions therefore have
exactly the size and duration of ten copies. A verified sequence of
150 synchronizing 010 patterns bounds the effect of inverting each
three-instruction group. The seed's exceptional interval is contained
in sites `-1964-2661*(N/3)` through 5. The right tail is zero.

The copy instruction uses the packed command `0xed0076`. Each
destination is preloaded to 11 two ticks after its copy starts.
Thirteen ticks later the same two rays contain the program result.
The first data cell of copy j, starting at 1, is at physical site
`-30*N-9*j` and tick `50*N+15*j`. The other data cell lies four
sites to its right. These are ordinary Rule 30 readings.

## Simultaneous growth

For each requested number of copies, widely spaced addresses put all
the preloads on one common row and all the corresponding results on
another common row 13 ticks later. Earlier addresses reappear on
every later such snapshot. The times are obtained by the dyadic
return of the appropriate finite moving strip. The Python replay
uses adjacent copies. The proof covers all lengths including the
large delays for the simultaneous readings.

The copies all store the same computed two-bit answer. Earlier
loaded pairs can carry arbitrary independent data. The copy field
does not create new independent symbols.

The Lean namespace is `Rule30.PhaseReader.Memory.Route.Waves.Dock`.

| Module | Result |
| --- | --- |
| `SecondDock` | `Ready.preload`, `Ready.all`, `shield` prove the repeated copy and the synchronizing strip |
| `SecondContinuation` | `fixed_tails`, `Carry.pass`, `continuous` connect all programmed writes to the copy clock |
| `SecondArchive` | `archive`, `changed` give the growing array and the effect of the early intervention |
