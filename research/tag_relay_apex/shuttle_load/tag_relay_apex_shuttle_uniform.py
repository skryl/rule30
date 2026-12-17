"""Fixed-exterior compiler for X/Y Bobbin input with a trailing zero.

Describing the board is cheap. Materializing the entire western word
is expensive even for the shortest input covered by the theorem.
"""
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _stock
from research.double_tape.remote.double_tape_remote import Board, WEST
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES
from research.general.rule30.rule30 import Row, binary
from research.two.five_velocity.two_five_velocity import _load
from research.tag_relay_apex.pin import tag_relay_apex_pin as pin
from research.tag_relay_apex.shuttle_load.tag_relay_apex_shuttle_load import WAITING, commands


CLOSING = tuple(tuple(2 if pin.ARRIVE[b][i] == 14 else 0 for b in range(2))
                for i in pin.ENCODE)


def decode(raw):
    """Extract the third bit of each complete group of five."""
    return binary(raw)[:len(raw)//5*5][2::5]


@dataclass(frozen=True)
class Layout:
    tables: tuple

    @property
    def duration(self):
        return len(self.tables)*pin.PERIOD

    @property
    def turns(self):
        return 20+self.duration//4

    @property
    def station(self):
        return 65+120*self.turns

    @property
    def date(self):
        return self.duration+78+820*self.turns

    @property
    def cut(self):
        t = self.duration
        return 10*t+715-101*(28+(35*t+100)//101)

    @property
    def start(self):
        return self.station+self.cut

    @property
    def size(self):
        return 38-self.cut

    def board(self, *, backend="auto"):
        """Materialize the fixed-tail encoding. Check size before calling."""
        depth = -self.cut-self.duration-156
        future = _load(_stock(-depth-13, depth), backend)
        west = pin.supply(self.tables, future, backend)
        if len(west) != -self.cut:
            raise AssertionError("incorrect command length")
        row = Row(west+word(PHASES[WAITING], 38), self.start, WEST)
        return Board(row, self.duration, self.turns)


def layout(raw):
    """Use one table per record, ten FIFO pops, one guard projection."""
    u = decode(raw)
    return Layout(commands(u)[:len(u)+10]+(CLOSING,))
