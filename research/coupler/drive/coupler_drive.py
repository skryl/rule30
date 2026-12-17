"""Project a repeating Cell input trace onto unrestricted eastern columns.

The graph is checked for cycles after adding each new right-hand site.
An empty graph is an obstruction. A surviving graph is finite evidence.
"""

WEST = 0x3dc7fe
CANDIDATES = (0x170aa, 0x970aa, 0x972aa, 0x15700a,
              0x15702a, 0x297054, 0x2972aa)


def bit(w, t):
    return (w >> (t % 22)) & 1


def initial(profile):
    """Vertices are phases. Edges are indexed by the bit one site east."""
    graph = []
    for t in range(22):
        center = bit(profile, t)
        target = bit(profile, t+1)
        graph.append(tuple((t+1) % 22 if bit(WEST, t) ^ (center | e) == target
                           else -1 for e in (0, 1)))
    return graph


def extend(graph):
    """A new vertex consists of the old vertex and the chosen east bit.

    At a vertex on a cycle the center is 1 precisely when both eastern
    choices lead to the same successor. If the center is 0 the next
    center distinguishes the two choices, even after pruning.
    """
    out = []
    for edges in graph:
        west = int(edges[0] == edges[1])
        for center, target in enumerate(edges):
            out.append(tuple(2*target+(west ^ (center | e)) for e in (0, 1))
                       if target >= 0 else (-1, -1))
    return prune(out)


def prune(graph):
    """Retain only edges on directed cycles, preserving bit labels."""
    reverse = [[] for _ in graph]
    for i, edges in enumerate(graph):
        for j in edges:
            if j >= 0:
                reverse[j].append(i)
    order = []
    seen = set()
    for start in range(len(graph)):
        if start in seen:
            continue
        stack = [start]
        while stack:
            i = stack.pop()
            if i < 0:
                order.append(~i)
            elif i not in seen:
                seen.add(i)
                stack.append(~i)
                stack.extend(j for j in graph[i] if j >= 0)
    component = {}
    index = {}
    for start in reversed(order):
        if start in component:
            continue
        stack = [start]
        group = []
        while stack:
            i = stack.pop()
            if i not in component:
                component[i] = start
                group.append(i)
                stack.extend(reverse[i])
        if len(group) > 1 or start in graph[start]:
            for i in group:
                index[i] = len(index)
    return [tuple(index[j] if j >= 0 and component[j] == component[i] else -1
                  for j in graph[i]) for i in index]


def obstruction(profile, until=68, budget=20000):
    """Return the total strip width of a rejection or None if unresolved."""
    graph = initial(profile)
    for width in range(12, until+1):
        graph = extend(graph)
        if not graph:
            return width
        if len(graph) > budget:
            return None
    return None
