"""Sample many windows on a single exact Rule 30 light cone."""
from pathlib import Path
from subprocess import run

EXE = Path(__file__).with_name("orbit_fast")


def cone(row, lo, stop):
    """Pack the initial interval [lo,stop), extending both periodic tails."""
    a, b = row.start, row.start+len(row.data)
    def repeat(s, start, length):
        if length <= 0:
            return ""
        i = start % len(s)
        return (s*((i+length+len(s)-1)//len(s)))[i:i+length]
    return (repeat(row.left[::-1], lo-a, min(a, stop)-lo) +
            row.data[max(0, lo-a):max(0, stop-a)] +
            repeat(row.right, max(0, lo-b), stop-max(lo, b)))


def sample(row, windows, backend="auto"):
    """Return (selected backend, raw strings), indexed by (tick, site, width)."""
    windows = list(windows)
    if not windows or any(t < 0 or w < 1 for t, _, w in windows):
        raise ValueError("supply nonempty windows with positive widths at nonnegative ticks")
    if any(a[0] > b[0] for a, b in zip(windows, windows[1:])):
        raise ValueError("times must be nondecreasing")
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        from channel import observe
        return "python", list(observe(row, windows))
    left = min(j-t for t, j, _ in windows)
    right = max(j+t+w for t, j, w in windows)
    text = cone(row, left, right)+"\n"
    text += "".join(f"{t} {j-left-t} {w}\n" for t, j, w in windows)
    result = run([EXE, backend], input=text, capture_output=True, text=True, check=True)
    name, *samples = result.stdout.splitlines()
    if [len(s) for s in samples] != [w for _, _, w in windows]:
        raise RuntimeError("incomplete output from orbit_fast")
    return name, samples
