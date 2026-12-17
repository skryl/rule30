"""Regenerate the OR gate certificate and replay its stationary signal."""
from research.coupler.overview.coupler import PHASE, WALL, successors
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK, PACKET, SAFE

BASE = 0x8C2ADB47
IDLE = "0001"
LATENCY = 85


def gate(word):
    if len(binary(word)) != 4:
        raise ValueError("supply four bits from west to east")
    return BASE | (int(word[::-1], 2) << 32)


def stages(lock):
    """Track all sixteen cases using sets with a six-bit free suffix."""
    words = {BASE | (n << 32) for n in range(16) if (n == 8) == lock}
    width = 36
    stop = 55 if lock else LATENCY
    for t in range(stop+1):
        size = width-6
        fixed = min(words) % (1 << size)
        free = tuple(x >> size for x in sorted(words))
        if any(x % (1 << size) != fixed for x in words):
            raise AssertionError("unshared bits")
        yield size, fixed, free
        if t == stop:
            break
        phase = (PHASE+t) % 13
        if not (CLOCK >> phase & 1) and any(w & 1 for w in words):
            raise AssertionError("early pulse")
        words = successors(words, width, phase)
        delta = 0
        first = min(words)
        for w in words:
            delta |= w ^ first
        if delta:
            width = min(width, (delta & -delta).bit_length()+5)
            words = {w % (1 << width) for w in words}
    if lock:
        safe = SAFE
        for p in range((PHASE+stop) % 13):
            safe = successors(safe, 11, p)
        if width < 11 or any(w % 2048 not in safe for w in words):
            raise AssertionError("failed lock")
    elif width < 16 or any(w % 65536 != PACKET for w in words):
        raise AssertionError("failed packet")


def certificate():
    """Deterministic text of the two Lean path definitions."""
    def stage(s):
        f, bits, free = s
        return f"⟨{f},{bits:#x},[{','.join(map(str, free))}]⟩"
    parts = []
    for lock, name in ((False, "high"), (True, "low")):
        first, *rest = map(stage, stages(lock))
        parts.append(f"def {name} : Stage := {first}\n"
                     f"def {name}Path : List Stage :=\n  ["+",\n   ".join(rest)+"]")
    return "\n\n".join(parts)


def replay(word, links=1, suffix="", backend="auto"):
    if links < 0:
        raise ValueError("expected nonnegative distance")
    row = Row(f"{gate(word):036b}"[::-1]+suffix, 41*links+1, WALL)
    due = LATENCY+129*links
    windows = [(t, 0, 17) for t in range(due+32)]
    engine, rows = sample(row, windows, backend)
    hit = next((t for t, w in enumerate(rows) if w.startswith("01")), None)
    miss = next((t for t in range(13, len(rows)) if rows[t][0] != rows[t-13][0]), None)
    if word == IDLE:
        if (hit, miss) != (None, None):
            raise AssertionError("false alarm")
    else:
        if (hit, miss) != (due, due+1) or int(rows[due][1:][::-1], 2) != PACKET:
            raise AssertionError("missing pulse")
    return engine, hit, miss


if __name__ == "__main__":
    for i in range(16):
        w = f"{i:04b}"
        print(w, *replay(w))
    print("step counts", len(list(stages(False)))-1, len(list(stages(True)))-1)
