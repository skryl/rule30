"""Check a fixed high at 122 after the controlled write on 118."""

from research.coupler.stripe_bank import coupler_stripe_bank_window as window


TIME = 310000
TARGET = 214124


def initial(q, r, extra=122):
    x = window.initial(q, r, pins=True)
    if extra is None:
        return x
    if extra < 120:
        raise ValueError("the extra high must follow the pin program")
    return window.Row(x.data+"0"*(extra-120)+"1", 1, left=x.left)


def inspect(q, r, *, extra=122, backend="auto"):
    """Read three entire positive prefixes, plus the early register."""
    x = initial(q, r, extra)
    early = [(t, 117-t, 2) for t in (44, 45)]
    prefixes = [(t, 1-t, TARGET) for t in (TIME, TIME+16, TIME+32)]
    engine, values = window.sample(x, early+prefixes, backend)
    if values[0] != f"{1-q}{r ^ (1-q)}" or int(values[1][-1]) != (q & (1-r)):
        raise AssertionError("first conditional write")
    a, b, c = values[2:]
    if not (a == c and a[:-1] == b[:-1] and a[-1] != b[-1]):
        raise AssertionError("target half-period")
    if int(b[117 if q else TARGET-1]) != r and extra == 122:
        raise AssertionError("raw data at the selected address")
    return engine, a, b, c


def compare(q, *, extra=122, backend="auto"):
    name, a, b, c = inspect(q, 0, extra=extra, backend=backend)
    _, d, e, f = inspect(q, 1, extra=extra, backend=backend)
    first = next((i+1 for i, (u, v) in enumerate(zip(a, d)) if u != v), None)
    if extra == 122 and first != (118 if q else TARGET):
        raise AssertionError(("address", first))
    if not q and extra == 122:
        if a[:-1] != d[:-1] or (a[-1], d[-1], b[-1], c[-1]) != ("1", "0", "0", "1"):
            raise AssertionError("Fork.certificate")
    return name, first, tuple(frame[-1] for frame in (a, d, b, e, c, f))


if __name__ == "__main__":
    for control in (0, 1):
        print("Control", control, compare(control), flush=True)
    for position in (None, 120, 121):
        print("Control 0, extra high at", position, compare(0, extra=position), flush=True)
