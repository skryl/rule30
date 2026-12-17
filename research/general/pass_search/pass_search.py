"""Search for a single block dictionary decoding all silent pilot passes."""
from research import REPO_ROOT
import argparse
from dataclasses import asdict, dataclass
from itertools import islice, product
import json
from pathlib import Path
import subprocess

from research.general.rule30.rule30 import Program, Row, binary, words


ROOT = REPO_ROOT
PILOT = Program(("10", "01", ""))


@dataclass(frozen=True)
class Layout:
    """Only the input data used on nonempty tapes. Periods point outwards."""
    zero: str
    one: str
    end: str
    header: str
    left: str
    right: str

    def __post_init__(self):
        if not (len(self.zero) == len(self.one) == len(self.end) >= 2):
            raise ValueError("expected equal block widths >= 2")
        if len({self.zero, self.one, self.end}) != 3:
            raise ValueError("ambiguous input dictionary")
        for value in asdict(self).values():
            if not binary(value):
                raise ValueError("empty block or period")

    def encode(self, word):
        data = self.header + "".join(self.one if x == "1" else self.zero for x in binary(word))
        return Row(data + self.end, left=self.left, right=self.right)


def advance(phase, slots, program=PILOT, mark=2):
    """The padded scan in Rule30/Plan/Pass.lean. A dot is a gap."""
    if not 0 <= phase < len(program.rules) or not 0 <= mark < len(program.rules):
        raise ValueError("invalid phase or mark")
    width = max(2, max(map(len, program.rules)))
    out = []
    hit = False
    for c in slots:
        if c not in "01.":
            raise ValueError("invalid slot")
        hit |= c == "1" and phase == mark
        appendant = program.rules[phase] if c == "1" else ""
        out.append(appendant.ljust(width, "."))
        if c != ".":
            phase = (phase + 1) % len(program.rules)
    return phase, "".join(out), hit


@dataclass(frozen=True)
class Trial:
    word: str
    number: int
    ticks: int
    expected: str


def trials(width, tau, bound, passes):
    """Only necessary conditions. Drop empty inputs and stop at the first mark.

    An observation at a later checkpoint is always computed from tick zero.
    All unmarked outputs, including the end symbol, must be decodable.
    """
    if width < 2 or min(tau, bound, passes) < 1:
        raise ValueError("invalid block width, clock or search bounds")
    cases = []
    for word in words(bound):
        if not word:
            continue
        phase, slots, ticks = 0, word, 0
        for j in range(1, passes+1):
            ticks += tau*len(slots) + width
            phase, slots, hit = advance(phase, slots)
            if hit:
                break
            cases.append(Trial(word, j, ticks, slots + "$"))
    return sorted(cases, key=lambda c: (c.number, len(c.word), c.word))


def initial_table(layout, context):
    """All windows that can occur on nonempty input words of any length."""
    b, h = len(layout.zero), len(layout.header)
    if not 0 <= context <= b:
        raise ValueError("context must be between zero and the slot width")
    if not context:
        return {layout.zero: "0", layout.one: "1", layout.end: "$"}
    table = {}
    # Each side fits in one adjacent block, including the header and tail.
    for word in words(3):
        if word:
            row = layout.encode(word)
            for j, label in enumerate(word+"$"):
                start = h + j*b - context
                key = "".join(str(row[i]) for i in range(start, start+b+2*context))
                table[key] = label  # distinct canonical centers
    return table


def conflict(layout, cases, *, gap=None, exact=False, context=0):
    """Independently infer a dictionary from the scalar trajectories."""
    b, h = len(layout.zero), len(layout.header)
    table = initial_table(layout, context)
    if context and (gap is not None or exact):
        raise ValueError("canonical full words require zero context")
    if gap is not None:
        if gap in table or len(binary(gap)) != b:
            raise ValueError("invalid gap block")
        table[gap] = "."
    canonical = {v: k for k, v in table.items()}
    for case in cases:
        row = layout.encode(case.word)
        cone = row.cone(h-context, h + b*len(case.expected) - 1 + context, case.ticks)
        cells = next(islice(cone, case.ticks, None))
        for j, label in enumerate(case.expected):
            chunk = "".join(map(str, cells[j*b:(j+1)*b+2*context]))
            if exact and canonical.setdefault(label, chunk) != chunk:
                return dict(word=case.word, number=case.number, ticks=case.ticks,
                            site=h+j*b-context, block=chunk, expected=canonical[label])
            seen = table.setdefault(chunk, label)
            if seen != label:
                return dict(word=case.word, number=case.number, ticks=case.ticks,
                            site=h+j*b-context, block=chunk, expected=label, previous=seen)
    return None


def native(width, header, left, right, cases, threads=1, backend="auto", context=0):
    args = [width, header, left, right, threads, backend, context]
    command = [str(ROOT / "pass_fast"), *map(str, args)]
    data = "".join(f"{t.word} {t.ticks} {t.expected}\n" for t in cases)
    proc = subprocess.run(command, input=data, capture_output=True, text=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    result = json.loads(proc.stdout)
    if len(result["prefixes"]) != len(cases):
        raise RuntimeError("incomplete native response")
    for j, prefix in enumerate(result["prefixes"]):
        if prefix["code"] is not None:
            failure = conflict(Layout(**prefix["code"]), cases[:j+1], context=context)
            if failure:
                raise RuntimeError(f"native representative failed scalar replay: {failure}")
    return result


def synthesize(width, cases, timeout=5000, exact=False):
    """Z3 search with arbitrary shared exteriors, independent of the native kernel.

    Each site touched by a cone outside the data gets its own bit, shared
    across all inputs at the same distance from the data. For a SAT model,
    place the left bits in the header and repeat the right bits as a period.
    These extensions are invisible to the observations in the query.
    """
    import z3

    if width < 2 or not cases or timeout <= 0:
        raise ValueError("invalid width, empty trial set or nonpositive timeout")
    nl = max(c.ticks for c in cases)
    nr = max(c.ticks + width*(len(c.expected)-len(c.word)-1) for c in cases)
    if min(nl, nr) < 1:
        raise ValueError("expected nonempty background cones")
    solver = z3.SolverFor("QF_BV")
    solver.set(timeout=timeout)
    left = z3.BitVec("left", nl)
    right = z3.BitVec("right", nr)
    block = {s: z3.BitVec(s, width) for s in "01$."}
    solver.add(z3.Distinct(*block.values()))
    seen = {s: [value] for s, value in block.items()}
    for c in cases:
        # Bit zero is the leftmost site. The edge artifacts of the shifts
        # cannot enter any observed block within the allocated time.
        x = z3.Concat(right, block["$"], *[block[k] for k in reversed(c.word)], left)
        for _ in range(c.ticks):
            x = (x << 1) ^ (x | z3.LShR(x, 1))
        for j, s in enumerate(c.expected):
            pos = nl + j*width
            y = z3.Extract(pos+width-1, pos, x)
            if exact or width == 2:  # four possible words and four labels
                solver.add(y == block[s])
            else:
                for other, values in seen.items():
                    if other != s:
                        solver.add(*[y != v for v in values])
                seen[s].append(y)
    result = solver.check()
    if result == z3.unknown:
        return dict(status="unknown", reason=solver.reason_unknown())
    if result == z3.unsat:
        return dict(status="unsat")
    model = solver.model()

    def value(x):
        number = model.eval(x, model_completion=True).as_long()
        return format(number, f"0{x.size()}b")[::-1]

    layout = Layout(*(value(block[k]) for k in "01$"), value(left), "0", value(right))
    failure = conflict(layout, cases, gap=value(block["."]), exact=exact)
    if failure:
        raise RuntimeError(f"Z3 model failed scalar replay: {failure}")
    return dict(status="sat", layout=asdict(layout), gap=value(block["."]))


def check(width, header, left, right, tau, bound=4, passes=3, threads=1, backend="auto", context=0):
    cases = trials(width, tau, bound, passes)
    result = native(width, header, left, right, cases, threads, backend, context)
    prefixes = result["prefixes"]
    counts = []
    for prefix in prefixes:
        counts.append(prefix["matches"])
        if not prefix["matches"]:
            break
    record = dict(width=width, header=header, left=left, right=right, tau=tau,
                  tested=result["tested"], backend=result["backend"], counts=counts)
    if context:
        record["context"] = context
    if counts[-1]:
        record["layout"] = prefixes[-1]["code"]
    else:
        record["eliminated_by"] = asdict(cases[len(counts)-1])
        if len(counts) > 1:
            previous = prefixes[len(counts)-2]["code"]
            record["last_example"] = previous
            record["conflict"] = conflict(Layout(**previous), cases[:len(counts)], context=context)
            if not record["conflict"]:
                raise RuntimeError("eliminated representative still passes scalar replay")
    return record


def sweep(threads, backend, max_width=4, context=0):
    """Sum counts by header, slot width and clock over both period lengths."""
    for b, h, extra in product(range(2, max_width+1), range(3, 6), [0, 2]):
        tau = 2*b + extra
        counts = []
        tested = 0
        for left, right in product(range(1, 5), repeat=2):
            result = check(b, h, left, right, tau, threads=threads, backend=backend, context=context)
            tested += result["tested"]
            for j, n in enumerate(result["counts"]):
                if len(counts) <= j:
                    counts.append(0)
                counts[j] += n
        row = dict(width=b, header=h, tau=tau, left=[1, 2, 3, 4], right=[1, 2, 3, 4],
                   bound=4, passes=3, tested=tested, backend=result["backend"], counts=counts)
        if context:
            row["context"] = context
        yield row


def exterior_sweep(timeout=180000):
    """All one- and two-bit inputs with unrestricted shared left and right contexts."""
    for width in range(2, 5):
        for tau in (2*width, 2*width+2):
            cases = trials(width, tau, 2, 1)
            for exact in ([False] if width == 2 else [True, False]):
                result = synthesize(width, cases, timeout, exact)
                row = dict(width=width, tau=tau, bound=2, passes=1, exact=exact,
                           timeout=timeout, **result)
                if row["status"] == "sat":
                    layout = Layout(**row["layout"])
                    for b, p in [(3, 1), (2, 2)]:
                        row[f"failure_{b}_{p}"] = conflict(
                            layout, trials(width, tau, b, p), gap=row["gap"], exact=exact)
                yield row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sweep", action="store_true", help="use the fixed proof-plan grid")
    mode.add_argument("--exteriors", action="store_true", help="SMT sweep on the six shortest nonempty inputs")
    mode.add_argument("--smt", action="store_true", help="allow arbitrary shared exteriors")
    parser.add_argument("--exact", action="store_true", help="SMT only, one word per label")
    parser.add_argument("--timeout", type=int, help="SMT timeout in ms per query")
    parser.add_argument("--max-width", type=int, choices=range(2, 7), default=4,
                        help="last slot width in a sweep (default 4)")
    parser.add_argument("--backend", default="auto", choices=("auto", "avx512", "avx2", "scalar"))
    parser.add_argument("--context", type=int, default=0,
                        help="extra cells on each side of a decoded slot (native, at most width)")
    parser.add_argument("--threads", type=int, default=1)
    group = parser.add_argument_group("single search")
    for key, value in dict(width=2, header=3, left=4, right=4, tau=4).items():
        group.add_argument("--"+key, type=int, default=value)
    group.add_argument("--bound", type=int, help="input length (default 4, SMT 2)")
    group.add_argument("--passes", type=int, help="pass count (default 3, SMT 1)")
    args = vars(parser.parse_args())
    max_width = args.pop("max_width")
    smt, exact, timeout = args.pop("smt"), args.pop("exact"), args.pop("timeout")
    if timeout is None:
        timeout = 180000 if args["exteriors"] else 5000
    if args["bound"] is None:
        args["bound"] = 2 if smt else 4
    if args["passes"] is None:
        args["passes"] = 1 if smt else 3
    if not 0 <= args["context"] <= (2 if args["sweep"] else args["width"]):
        parser.error("--context must be between 0 and the smallest slot width")
    if args["context"] and (smt or args["exteriors"]):
        parser.error("--context is implemented by the native runner")
    if exact and not smt:
        parser.error("--exact requires --smt")
    if args.pop("exteriors"):
        for row in exterior_sweep(timeout):
            print(json.dumps(row), flush=True)
    elif args.pop("sweep"):
        for row in sweep(args["threads"], args["backend"], max_width, args["context"]):
            print(json.dumps(row), flush=True)
    elif smt:
        cases = trials(args["width"], args["tau"], args["bound"], args["passes"])
        result = synthesize(args["width"], cases, timeout, exact)
        print(json.dumps(result, indent=2))
    else:
        print(json.dumps(check(**args), indent=2))
