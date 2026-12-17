"""Generate finite implication certificates for three westbound carriers."""

from argparse import ArgumentParser

from research.general.carrier.carrier import ring

CASES = [(3, 3, 18, 2), (5, 5, 20, 2), (4, 3, 28, 1)]


def columns(order, previous, period):
    """Temporal columns in moving coordinates. Start east of the zero line."""
    traces = ring(order, previous)
    n = len(traces)
    return [
        sum(((traces[(i + 1 + 2*t) % n] >> (t % order)) & 1) << t
            for t in range(period))
        for i in range(n)
    ]


def step(x):
    return x ^ ((x >> 1) | (x >> 2))


def prior(x, width, high):
    for i in reversed(range(width)):
        high = 2*high + (((x >> i) & 1) ^ bool(high & 3))
    return high


def solve(a, b, c, period, max_width=24):
    """Lift the possible suffixes one bit at a time and trim dead states.

    The first two columns a,b are prescribed. The survivor sets contain
    only the unknown upper columns beginning with c. Keep the reasons for
    each deletion so the final proof can omit unrelated states.
    """
    keep = [set() for _ in range(period)]
    for t in range(period):
        s = (t + 1) % period
        head = ((a >> t) & 1) + 2*((b >> t) & 1)
        result = ((a >> s) & 1) + 2*((b >> s) & 1)
        keep[t] = {u for u in range(4) if step(head + 4*u) & 3 == result}
    possible, reasons = {}, {}
    for m in range(2, max_width + 1):
        if m > 2:
            keep = [row | {x + (1 << (m - 1)) for x in row} for row in keep]
        reasons[m] = [{} for _ in keep]
        mask = (1 << (m - 2)) - 1
        while True:
            low = [{x & mask for x in row} for row in keep]
            later = [{step(x) & mask for x in row} for row in keep]
            invalid = []
            for t, row in enumerate(keep):
                bad = {}
                for x in row:
                    if x & mask not in later[t - 1]:
                        bad[x] = "past"
                    elif step(x) & mask not in low[(t + 1) % period]:
                        bad[x] = "future"
                invalid.append(bad)
            if not any(invalid):
                break
            for t, bad in enumerate(invalid):
                keep[t] -= bad.keys()
                reasons[m][t].update(bad)
        possible[m] = keep
        if all(x & 1 == (c >> t) & 1 for t, row in enumerate(keep) for x in row):
            return possible, reasons
    raise ValueError("width insufficient to force the next column")


def exclusions(a, b, c, period):
    possible, reasons = solve(a, b, c, period)
    nodes = {}

    def reduced(t, m, x):
        # Reuse an exclusion already proved at a shorter prefix.
        while m > 2 and x not in possible[m][t] and x not in reasons[m][t]:
            m -= 1
            x &= (1 << m) - 1
        return t, m, x

    def prove(t, m, x):
        if (t, m, x) in nodes:
            return
        if m == 1 or x in possible[m][t]:
            action = "up"
            children = [(t, m + 1, x), (t, m + 1, x + (1 << m))]
        elif m == 2:
            action, children = "bad", []
        else:
            action = reasons[m][t][x]
            if action == "past":
                children = [reduced((t - 1) % period, m, prior(x, m - 2, high))
                            for high in range(4)]
            else:
                base = step(x) % (1 << (m - 2))
                children = [reduced((t + 1) % period, m, base + (high << (m - 2)))
                            for high in range(4)]
        for child in children:
            prove(*child)
        nodes[t, m, x] = action, children

    for t in range(period):
        prove(t, 1, 1 - ((c >> t) & 1))
    return nodes


def pack(nodes, period, c):
    pos, cost, words = {}, {}, []
    for node, (action, children) in nodes.items():
        p, w, x = node
        tag = ["bad", "up", "future", "past"].index(action)
        refs = sum((len(words) - 1 - pos[y]) << (12*i) for i, y in enumerate(children))
        direction = {"future": 1, "past": -1}.get(action, 0)
        left = max([0] + [cost[y][0] - direction for y in children])
        right = max([1] + [cost[y][1] + direction for y in children])
        cost[node] = left, right
        pos[node] = len(words)
        assert len(words) < 4096 and p < 128 and w < 32 and x < 2**24
        assert max(left, right) < 64
        words.append(((tag + 4*refs) << 48) | p | (w << 7) | (x << 12) |
                     (left << 36) | (right << 42))
    last = sum((len(words) - 1 - pos[p, 1, 1 - ((c >> p) & 1)]) << (12*p)
               for p in range(period))
    return words, last, max(x for x, _ in cost.values()), max(y for _, y in cost.values())


def format_words(words):
    return ",\n  ".join(",".join(hex(x) for x in words[i:i+4])
                         for i in range(0, len(words), 4))


def emit(order, previous, period, index):
    a, b, c = columns(order, previous, period)[index:index+3]
    nodes = exclusions(a, b, c, period)
    words, refs, left, right = pack(nodes, period, c)
    key = f"k{period}" + ("a" if index == 0 else "b")
    return f"""
def {key} : Lane := ⟨{period},{hex(a)},{hex(b)}⟩

private def proof{key} : List Nat := [
  {format_words(words)}]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem force{key} : Forces {key} {hex(c)} {left} {right} :=
  forces {key} {hex(c)} {left} {right} {hex(refs)} proof{key} (by decide) (by decide +kernel)
"""


def table():
    header = """import Rule30.ForwardLoomRigidityVerify

/-! Regenerate with forward_loom_rigidity.py. Each packed numeral
specifies a local exclusion and the earlier exclusions it uses. -/
namespace Rule30.ForwardLoom.Rigidity
"""
    return (header +
            "".join(emit(s, q, k, b) for s, q, k, n in CASES for b in range(n)) +
            "\nend Rule30.ForwardLoom.Rigidity\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    if parser.parse_args().lean:
        print(table(), end="")
    else:
        for s, q, k, n in CASES:
            for b in range(n):
                x, y, z = columns(s, q, k)[b:b+3]
                rules, _, lo, hi = pack(exclusions(x, y, z, k), k, z)
                print(f"K={k} pair={b} rules={len(rules)} ticks=-{lo}..+{hi}")
