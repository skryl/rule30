# Lengthening the last Apex read without changing the background

The [finite Apex program](../selvedge/README.md) permits any
additional multiple of 101 spins on the final reader. A longer read
can accommodate a detector that needs a larger window. The program,
intermediate returns and final phase being queried stay unchanged.
The extra spins affect the packet after that query.

For a program of total duration T and any nonnegative r, take

    c = 101r + (27(T + 12) mod 101)
    U = T + 16702 + 86c
    S = U + 662

The last return lands one site east at U. Every site at or west of
−884 resumes the same period-101 background from S onwards. This
holds for every initial phase. The complete encoding has at most
25T + 636,554 + 217,150r sites between the same two outward periods.

## A shorter replay

Retaining only the last U + 3966 western sites preserves the sensor
at every tick through S + 2420 inclusive. The terminal operation
depends on U − T − 1 western cells plus the chosen continuation.
Keeping the first 3,967 continuation cells therefore covers the
entire sensor cone to this bound. Beyond that horizon the all-time
stock theorem concerns the complete encoding.

```sh
make orbit_fast preload_fast
python3 -m research tag_relay_apex_selvedge_wide 5 24
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_selvedge_wide.py'
lake build Rule30.TagRelayApexSelvedgeWideCode Rule30.TagRelayApexSelvedgeWideCone
```

This example begins in phase 5 with no prior commands. The final
reader uses 2,445 spins. The sensor resumes stock at tick 227634.
The executable combines consecutive spin commands by recursively
joining two shorter stacks and computing their common boundary.
`suffix` returns the short replay row and `full` constructs the whole
periodic encoding.

* [Wide](../../../Rule30/TagRelayApexSelvedgeWide.lean) proves return, terminal
  separation and the common exterior.
* [WideCode](../../../Rule30/TagRelayApexSelvedgeWideCode.lean) gives an explicit
  encoding even when r varies with the input.
* [WideCone](../../../Rule30/TagRelayApexSelvedgeWideCone.lean) proves the
  shorter replay bound.

The Lean namespace is `Rule30.TagRelay.Apex.Selvedge.Wide`.
