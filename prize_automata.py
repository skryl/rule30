"""Exact DFAO sizes for finite prefixes of the single-seed center column.

    python3 prize_automata.py 12
    python3 prize_automata.py 12 --certificate

One machine reads every index below 2**width in canonical binary, most
significant bit first. The output on "0" is constrained, the empty word
and strings with redundant leading zeros are unconstrained. The minimum
counts the initial state. No finite result gives a general time bound.
"""

import argparse
from dataclasses import dataclass

from prize_discrepancy import center_bits


def center_trace(n: int) -> bytes:
    """Return one byte (0 or 1) per tick, starting at tick zero."""
    bits = center_bits(n).to_bytes((n + 7) // 8, "little")
    unpack = [bytes((b >> i) & 1 for i in range(8)) for b in range(256)]
    return b"".join(unpack[b] for b in bits)[:n]


def signature(trace: bytes, p: int, depth: int | None = None) -> bytes:
    """Responses to suffixes of increasing length and binary value.

    With a power of two samples, observations for each positive prefix
    comprise complete levels of the suffix tree, possibly just its root.
    """
    if p <= 0:
        raise ValueError("expected a positive prefix")
    limit = len(trace)
    if depth is not None:
        if depth < 0:
            raise ValueError("negative suffix depth")
        limit = min(limit, p << (depth + 1))
    parts = []
    width = 1
    while p < limit:
        parts.append(trace[p:p+width])
        p *= 2
        width *= 2
    return b"".join(parts)


def _representatives(trace: bytes, depth: int | None = None) -> tuple[list[int], list[int]]:
    """Map each positive prefix to a maximal signature extending its own.

    Visiting shorter inputs first visits longer signatures first. A new
    signature is maximal exactly when no earlier one extends it. Its
    truncations are then covered at every shorter complete level.
    """
    if len(trace) < 2 or len(trace) & (len(trace) - 1) or max(trace) > 1:
        raise ValueError("expected 2**k binary samples with k positive")
    cover = {}
    reps = []
    states = [0] * len(trace)
    for p in range(1, len(trace)):
        s = signature(trace, p, depth)
        if s not in cover:
            state = len(reps)
            reps.append(p)
            size = len(s)
            while size:
                cover.setdefault(s[:size], state)
                size //= 2
        states[p] = cover[s]
    return reps, states


@dataclass(frozen=True)
class Automaton:
    initial: int
    output: bytes
    transitions: tuple[tuple[int, int], ...]
    # One positive witness for every forced state. The initial state,
    # when separate, has no positive witness and is the last state.
    witnesses: tuple[int, ...]

    def predict(self, n: int) -> int:
        if n < 0:
            raise ValueError("negative index")
        q = self.initial
        for bit in bin(n)[2:]:
            q = self.transitions[q][int(bit)]
        return self.output[q]

    def packed(self) -> tuple[int, int, int]:
        """Bits per target, packed transitions and packed Moore outputs.

        Entry 2*q+b is the target from state q on bit b, with entry
        zero at the low end. The Lean replay unpacks the same ordering.
        """
        width = max(1, (len(self.output) - 1).bit_length())
        table = sum(v << (width * (2*q+b)) for q, row in enumerate(self.transitions)
                    for b, v in enumerate(row))
        outputs = sum(v << q for q, v in enumerate(self.output))
        return width, table, outputs


def minimize(trace: bytes) -> Automaton:
    """Construct a smallest DFAO on all canonical indices of a dyadic sample.

    Distinct maximal signatures disagree on a common suffix, so they
    require different states. Routing each child to a maximal extension
    realizes all those signatures by induction on remaining input length.

    To reuse a forced state as the initial one, its 0 child must output
    trace[0] and its 1 child must agree with the signature at prefix 1
    wherever observed. The latter transition can then be redirected to
    prefix 1. Leaves impose no child constraints. If no state qualifies,
    one extra initial state is necessary and sufficient.
    """
    reps, states = _representatives(trace)
    outputs = bytearray(trace[p] for p in reps)
    # Default transitions out of leaves are unconstrained.
    edges = [(states[2*p], states[2*p+1]) if 2*p < len(trace) else (0, 0)
             for p in reps]
    one = signature(trace, 1)
    if trace[0] in outputs:
        for q, p in enumerate(reps):
            if 2*p >= len(trace):
                edges[q] = (outputs.index(trace[0]), states[1])
            elif trace[2*p] == trace[0] and one.startswith(signature(trace, 2*p+1)):
                edges[q] = (edges[q][0], states[1])
            else:
                continue
            return Automaton(q, bytes(outputs), tuple(edges), tuple(reps))
    # The fresh state can also supply the output on the one-letter word 0.
    initial = len(reps)
    outputs.append(trace[0])
    edges.append((initial, states[1]))
    return Automaton(initial, bytes(outputs), tuple(edges), tuple(reps))


def certificate(trace: bytes, depth: int = 3) -> list[int]:
    """Ordered witnesses for the Lean lower bound, including a separate start.

    The lower bound uses only suffixes through depth, even when the full
    sample contains more information. Reject if these suffixes cannot
    separate the initial state from every witness.
    """
    reps, _ = _representatives(trace, depth)
    one = signature(trace, 1, depth)
    for p in reps:
        if 2*p >= len(trace) or (
                trace[2*p] == trace[0] and one.startswith(signature(trace, 2*p+1, depth))):
            raise ValueError(f"initial state not separated from prefix {p}")
    return sorted(reps, key=lambda p: signature(trace, p, depth))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, help="maximum binary input length")
    parser.add_argument("--certificate", action="store_true",
                        help="print the Lean witness list and packed transition and output tables")
    args = parser.parse_args()
    if args.width < 1:
        parser.error("width must be positive")
    trace = center_trace(1 << args.width)
    if args.certificate:
        try:
            print(certificate(trace))
        except ValueError as err:
            parser.error(str(err))
        machine = minimize(trace)
        width, table, outputs = machine.packed()
        print(f"initial {machine.initial}, {width} bits per target")
        print(f"table {table:#x}\noutputs {outputs:#x}")
        return
    machine = minimize(trace)
    for i, bit in enumerate(trace):
        if machine.predict(i) != bit:
            raise AssertionError(f"incorrect output at index {i}")
    print(f"indices 0..{len(trace)-1}, {len(machine.witnesses)} positive witnesses, "
          f"minimum {len(machine.output)} states, all outputs checked")


if __name__ == "__main__":
    main()
