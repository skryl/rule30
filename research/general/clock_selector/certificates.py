"""Regenerate the small cover proposals checked by the Lean kernel."""

from .clock_selector import PACKET, RECEIVER, step


def reduce_prefixes(rows):
    """Forget redundant prefixes. A short prefix covers both longer endings."""
    rows = set(rows)
    for n, word in sorted(rows, reverse=True):
        last = 1 << (n-1)
        if (n, word ^ last) in rows:
            rows.discard((n, word))
            rows.discard((n, word ^ last))
            rows.add((n-1, word & (last-1)))
    first = min(n for n, _ in rows)
    shortest = {(n, word) for n, word in rows if not any(
        (k, word % (1 << k)) in rows for k in range(first, n))}
    return shortest if len(shortest) == len(rows) else reduce_prefixes(shortest)


def extend(rows):
    """Enclose every extension by at most four cylinders."""
    following = set()
    for n, word in rows:
        updated = step(word)
        following.add((n-1, updated % (1 << (n-1))))
        if word >> (n-1) == 0:
            following.add((n, updated ^ (3 << (n-2))))
    following = reduce_prefixes(following)
    while len(following) > 4:
        limit = max(n for n, _ in following)-1
        following = reduce_prefixes((min(n, limit), w % (1 << limit)) for n, w in following)
    return sorted(following)


def recipe(signal, lifted):
    phase = (28 if signal else 2) + 34*lifted
    tip = 0x18F15FD58 if signal else 0x722EABC6
    rows = [(426, RECEIVER[phase] | (tip << 392))]
    codes = 0
    for t in range(306):
        assert all(n >= 2 and word & 1 == t % 2 and word & 3 for n, word in rows)
        following = extend(rows)
        for pos, (k, result) in enumerate(following):
            # Store a parent, two higher bits and the amount of truncation.
            loss, parent, high = min(
                (n-k, i, q) for i, (n, x) in enumerate(rows) for q in range(4)
                if n >= k and step(x | (q << n)) % (1 << k) == result
            )
            assert loss < 15
            codes |= (1 + parent + 4*high + 16*loss) << (32*t+8*pos)
        # Test the proposal against ALL extensions, including ones not used
        # to produce the representatives stored in the certificate.
        for n, x in rows:
            for q in range(4):
                y = step(x | (q << n))
                assert any(k <= n and y % (1 << k) == z for k, z in following)
        rows = following
    assert all(n >= 2 and x & 3 == (1 if signal and lifted else 2) for n, x in rows)
    return codes


def cuts():
    """Shortest synchronizing words in order, filling the last packet."""
    x = PACKET[2]
    phases = []
    for _ in range(12):
        phases.append(x)
        x = step(x | (x << 456)) % (1 << 456)
    result = [0]
    for t in range(48):
        word = phases[-t % 12]
        states = {(0, 0), (0, 1), (1, 0), (1, 1)}
        for end in range(result[-1]+1, 457):
            bit = (word >> (456-end)) & 1
            states = {(bit ^ (b | c), b) for b, c in states}
            if len(states) == 1 and (t < 47 or end == 456):
                result.append(end)
                break
        else:
            raise AssertionError("could not recover the predecessor pair")
    return result


if __name__ == "__main__":
    print(cuts())
    for s in range(2):
        for b in range(2):
            print(s, b, hex(recipe(s, b)))
