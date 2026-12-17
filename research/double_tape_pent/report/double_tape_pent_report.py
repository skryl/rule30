"""The same fixed trit delimiter reads the five-state Rule 30 station."""
from research.double_tape_pent.overview.double_tape_pent import INITIAL, literal, table
from research.double_tape.quad_report.double_tape_quad_report import Station

PENT = Station(INITIAL, 46, table((0, 1, 1, 1, 1)))
patch = PENT.patch


if __name__ == "__main__":
    for value in (0, 1):
        m = patch([literal(value)], 0)
        print("bit", value, "report", m.hits(), "after flipping the pin",
              m.hits(flip=(533, -249)))
