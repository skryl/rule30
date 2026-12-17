"""Read a self-delimiting Track header at a genuine eastern strobe."""

from research.coupler.afterimage.coupler_afterimage import yard
from research.coupler.seal.coupler_seal import raw, LEADER
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def serial(label, backend="auto"):
    data = raw(label)
    x = yard(data)
    _, bits = sample(x, [(i, len(data)+1, 1) for i in range(len(data)+2)], backend)
    return "".join(bits)


def suffix(bits):
    """Recover the wake row in descending order, starting at the listener."""
    here = [int(b) for b in binary(bits)]
    east = [0]
    neighbor = []
    for b in here:
        neighbor.append(east[0])
        w = [b]+east+[0]
        east = [left ^ (mid | right) for left, mid, right in zip(w, w[1:], w[2:])]+[0]
    while here:
        yield here[0]
        west = [later ^ (b | e) for later, b, e in zip(here[1:], here, neighbor)]
        neighbor, here = here, west


def read(bits):
    """Recover the first whole label. Detection of a valid strobe is external."""
    reverse = [0, 0]
    for y in suffix(bits):
        reverse.append(y ^ (reverse[-1] | reverse[-2]))
        n = len(reverse)-2
        if n < 58 or (n-58) % 8:
            continue
        header = "".join(str(b) for b in reverse[:1:-1])
        if not header.startswith("1"+LEADER):
            continue
        field = header[1+len(LEADER):-5]
        label = field[3::8]
        if header == "1"+raw(label)+"1":
            return label, n
    return None
