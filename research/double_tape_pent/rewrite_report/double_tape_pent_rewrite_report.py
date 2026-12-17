"""Fixed terminal alarm and exterior for a finite sequence of remote rewrites."""
from research.double_tape_pent.report.double_tape_pent_report import PENT
from research.double_tape_pent.rewrite.double_tape_pent_rewrite import Pass
from research.double_tape.quad_report.double_tape_quad_report import LIMIT, Report, WEST, cut
from research.general.rule30.rule30 import Row


def patch(program, state, *, full=True, backend="auto"):
    """Install without evaluating the program or predicting the rewritten bits.

    Commands must constitute safe devices as in double_tape_pent_rewrite.Pass.
    The full patch uses the period-101 stock and the compact form suffices up
    through the terminal date.
    """
    program = tuple(program)
    if type(state) is not int or not 0 <= state < len(PENT.headers):
        raise ValueError("invalid station state")
    ticks = [0]
    for p in program:
        if not isinstance(p, Pass) or p.distance < 142 or p.period > LIMIT:
            raise ValueError("each pass needs distance >= 142 and period <= 9292")
        ticks.append(ticks[-1]+p.period)
    lower = PENT._tape(program, full, backend)
    header = f"{PENT.headers[state]:0{PENT.width}b}"[::-1]
    row = Row(lower+header, -2-len(lower), WEST if full else "0", "0")
    result = Report(row, tuple(ticks), ticks[-1]+PENT.closing.period, full)
    if row.start != (cut(result.erase) if full else -2-result.erase):
        raise AssertionError("stock cut misplaced")
    return result


if __name__ == "__main__":
    ops = Pass(142, 1), Pass(475, 0)
    report = patch(ops, 0)
    print("normal", report.hits())
    print("flipped", report.hits(flip=(ops[0].date, ops[0].site)))
