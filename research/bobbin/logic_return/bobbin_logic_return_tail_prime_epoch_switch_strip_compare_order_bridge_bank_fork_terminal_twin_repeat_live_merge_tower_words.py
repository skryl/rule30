"""Single-tick transitions and arbitrary high words on a period-one example."""

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat_live_merge_tower as tower
from research.general.rule30.rule30 import Row


def word(row, sites):
    return sum(int(row[j]) << i for i, j in enumerate(sites))


def transition(rows, sites):
    """Read out truth tables, checking the raw cell update in the original frame."""
    width = len(sites)
    count = 1 << width
    lookup = {word(row, sites): t for t, row in enumerate(rows[:count])}
    if len(lookup) != count:
        raise AssertionError("not all words were observed")
    tables = []
    for n, target in enumerate(sites):
        table = [None]*(1 << n)
        for bits, t in lookup.items():
            # Reuse this phase as the initial patch for an ordinary one-step run.
            patch = Row(rows[t])
            new = list(patch.cone(target-1, target-1, 1))[-1][0]
            control = patch[target-2]
            if patch[target-1] or int(rows[t+1][target]) != new or patch[target] ^ new != control:
                raise AssertionError(("local action", n, t))
            lo = bits % len(table)
            if table[lo] is not None and table[lo] != control:
                raise AssertionError(("uncontrolled higher bits", n, bits))
            table[lo] = control
        if sum(table) % 2 != 1:
            raise AssertionError(("even parity", n, table))
        tables.append(tuple(table))
    return lookup, tuple(tables)


def witnesses(rows, sites, lookup, tables):
    """For each lower input, keep all other sampled ranks fixed, including every upper word."""
    for n, table in enumerate(tables):
        target = sites[n]
        for j in range(n):
            lo = next(i for i, bit in enumerate(table)
                      if not i & (1 << j) and bit != table[i | (1 << j)])
            for high in range(1 << (len(sites)-n)):
                a = high << n | lo
                b = a | (1 << j)
                u, v = lookup[a], lookup[b]
                if rows[u][target] != rows[v][target] or rows[u+1][target] == rows[v+1][target]:
                    raise AssertionError(("distinguishing update", n, j, high))
                if rows[u][:sites[0]] != rows[v][:sites[0]]:
                    raise AssertionError("lower prefix")
                yield n, j, high, u, v


def replay(sites=tower.RANKS, start=200000, backend="auto"):
    name, rows = tower.traces(sites, start, backend)
    lookup, tables = transition(rows, sites)
    return name, tables, tuple(witnesses(rows, sites, lookup, tables))


if __name__ == "__main__":
    name, tables, pairs = replay()
    print(name, len(pairs), "one-bit comparisons")
    for site, table in zip(tower.RANKS, tables):
        print(site, "".join(map(str, table)))
