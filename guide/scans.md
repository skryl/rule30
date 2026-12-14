# VI. Scans and transformations

[Reading guide](../README.md#reading-guide) · [Paper, p. 84](https://rule30.computer/rule30-computer.pdf#page=84) · [Interactive circuits](https://rule30.computer/#circuits)

## How a scan uses the previous answer

A [programmable scan](../RING_SCAN.md) visits a finite vector of bits
in order. Its running state becomes an operand for the next update. A
sequence of these scans can add numbers of any chosen width. The compiler
chooses the number of scans and when to read the result.

In the [gate relay](../TWIN_RELAY.md) each gate writes both its answer
and its complement. One of those cells supplies an input to the next gate.
The other input comes from a packet. To program a computation with growing
memory, the running circuit would also need to choose and fetch new
operands.

## Which operations can a program supply?

**[8,192 actions on four cells](../ACTIONS.md).** One fixed 26-bit program
visits every map that freely supplied boundary signals can induce on a
four-cell strip. All 16 inputs use the same schedule. The observer chooses
which ticks to sample. An independent replay checks 1,048,576 input and
time combinations.

The [classification theorem](../TRANSIT_ACTIONS.md) tests whether a
sequence of freely chosen boundary signals can produce a given table of
outputs. The [physical coverage test](../TRANSIT_ENTROPY.md) asks how
many such operations one evolving exterior can supply. The [space
bound](../TRANSIT_COST.md) and [period test](../TRANSIT_MULTIPLE.md)
give necessary conditions for full coverage.

Three questions distinguish these claims. Who supplies the boundary
bits? Who chooses the sampling time? After one operation, which data
are available to the next?

---

Next · [VII. Paths to universality](universality.md)
