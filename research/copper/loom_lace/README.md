# Comparing arbitrary Lace operands by independent addresses

[Lean](../../../Rule30/CopperLoomLate.lean) · [Replay](copper_loom_lace.py) · [Tests](../../../tests/python/copper/test_copper_loom_lace.py)

For any two binary strings of the same width, the [Bobbin Lace
program](../../../Rule30/BobbinLaceEqual.lean) empties iff they coincide. The
[Loom](../loom/README.md) receiver at site 2 gives exactly that decision.
It watches for two consecutive zeros from initialization. Every unequal
pair produces the eleven-tick clock forever.

Convert **each string separately** to a natural number. Give its first
digit weight one, its second weight two and so on. Add a high terminal
bit above the last digit. Thus `100` maps to 9, `001` maps to 12, and
the empty string maps to 1. Each number p places its own two-site mask
at station 3p+2. The four toggled sites are always disjoint. The encoder
never compares the strings.

On equality with address p the first report is at 1194+1716p. The
true local AND is at tick 10 on the earlier station. The later probe
at tick 572p+11, site 593+572p, uses p equal to the smaller address.
It is high exactly on equality. Flipping either the early or late bit on
an independent copy reverses the permanent outcome. The actual detector
requires no probe or timing information.

For a width of n, the physical address lies in [2ⁿ, 2ⁿ⁺¹). The cost is
exponential. The spatial comparison is a baseline. No serial scan or
late decision by a running queue follows. The ordinary source's own
empty time on equality is 220n+34+75h, where h counts the high bits of
the first input. This date is absent from the installation. It precedes
the late probe. On a mismatch the source stays live.

[Loom.laceWired](../../../Rule30/CopperLoomLace.lean) also leaves the entire
eastern suffix free after the two stations. This permits an additional
computation there. The comparison already has its own independent
decision in the initial two masks.

```sh
lake build Rule30.CopperLoomLate
python3 -m unittest discover -s tests -p test_copper_loom_lace.py
python3 -m research copper_loom_lace 10 10 --diagnostic
python3 -m research copper_loom_lace 10 11 --diagnostic
```

The finite replay tests the stationary event before evaluating the
separate tag system. The all-time statement follows from the Lean proof.
