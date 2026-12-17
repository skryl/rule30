# A stationary Apex alarm changes the next return

The phase-five cell at **site −884, tick 2115** participates in the
return path. Raise it to one. On each of the fifteen other inputs this
changes exactly one zero to one. On phase five it leaves the row alone.
For every ordinary Apex return command, the same receiver gets the
phase-five message and the original western continuation. Every
extra spin and every certified landing map still works.

The comparison uses the original command and any admissible initial
row. All cells beyond the eastern edge of the register are free.
The comparison intervention is external. The unchanged computation
continues to test for actual emptiness.

## Carrier

On each non-five input the right-going carrier has left at least
16 sites of common periodic stock east of the sample. Six suffice.
A checked 101-cell strip, including the newly high site and its
six eastern neighbors, gives a phase-five lane entry 47 ticks later.
A second calculation reads every sensor bit through those 47 ticks.
There is a transient, so an artificially raised sample need not
imitate the clean seven-bit prefix followed by the full dense word.
The moving western edge agrees with the original command throughout
the flight. Only the ordinary zero-delay receipt certificate is needed
at the far end.

## Consequences for ε, ε, 011

On the [Apex tag register](../tag/README.md), the phase-five
response on either a cut or a print returns the empty tape. This
works at **any** visit. Measured from the raised sample, the 38-bit
message arrives at tick 14877 and the new register at tick 15265.
The same physical site −884 is high every 17380 ticks thereafter at
the corresponding sample. Starting on the returned row, both sparse
and dense detectors match precisely at starts `17380k + 2109` for
nonnegative k. This detector statement starts at the next visit
and makes no assertion about windows crossing the original intervention.

`Rule30.TagRelay.Apex.Reset.received` proves the result for arbitrary
aligned receivers with the required zero-delay certificate.
`Reset.returned` covers all ordinary landing commands.
`Tag.Reset.single`, `burst`, `message`, `returned`, `future`,
`feedback` and `detected` specialize it to the register.

```sh
lake build Rule30.TagRelayApexTagReset
python3 -m research tag_relay_apex_reset
python3 -m unittest discover -s tests -p 'test_tag_relay_apex_reset.py' -v
```

The tests check the carrier certificate, both command types and all
sixteen starting labels. They read the message, full returned phase
word, a complete extra western command, and the next detector event.
