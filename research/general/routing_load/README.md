# Three raw inputs for the reversible router

[Try the router](https://rule30.computer/#circuits?demo=programs&mode=router&word=010)

Place the following word in increasing site order. A is at site 0.

```text
0100110001000 A0BD100000
```

Only three cells vary. They store A, B and D at sites 0, 2 and 3.
After eight ticks a seven-cell packet starts at site −5. Its taps
at offsets 0, 3 and 6 read

```text
A, B, D XOR ((NOT A) AND (NOT B)).
```

This is a Toffoli operation with two negative controls. It exchanges
000 with 001 and leaves the six other three-bit words unchanged.

A compiled command list can be placed to the left of the loader. Its
contents depend only on the chosen commands. After the load, each
command operates directly on the preceding packet. Command 0 takes
15 ticks and moves seven sites left. Command 1 takes 11 ticks and moves
five sites left. Together these commands generate 192 permutations.
The loader is a single startup operation, so this result adds a way to
supply independent inputs without extending the command alphabet.

```sh
python -m research routing_load 010 --state 0
```

The raw input 000 becomes 001 after eight ticks. It proceeds through
000, 101 and 100 by ticks 23, 34 and 49.

[RoutingLoad.lean](../../../Rule30/RoutingLoad.lean) proves the three independent
input sites in `input_cells` and the physical packet at every program
split in `execute`. [routing_load.py](routing_load.py) reconstructs the
program exactly and replays the finite light cone.
