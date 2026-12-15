import Rule30.Quad.GliderThresholdCone

/-! Intermediate cones for the last idle card. Subdivide the
finish2Plan witness so its intermediate prefixes can be used
to check the stationary observation between handoffs. -/
namespace Rule30.Quad.Glider.Threshold
open Ruler Packet
open Tally (spot)
open Table (Part Reach)

def idle : Tally.Card := .probe true false
def lane (d n : Nat) := spot idle d n

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def plan1337 : List Part :=
    [.cone 11 7, .cone 8 5, .cone 8 7, .cone 9 4, .cone 7 6,
     .cone 12 5, .cone 7 6, .cone 10 6, .cone 9 6, .cone 7 6,
     .cone 9 6, .cone 9 6, .cone 8 6, .cone 6 5, .cone 6 6,
     .cone 11 5, .mask 57 7 893 0x601100110101102002020001102020000200202000200001101111111, .cone 7 3, .cone 6 5, .mask 21 6 847 0x302020001020020000200,
     .cone 7 6, .cone 9 7, .cone 5 5, .cone 7 6]

theorem lane1337 : Reach (lane 1081 1147) (lane 1337 815) :=
  Table.reach (l:=plan1337) (by decide +kernel) (by decide +kernel)

private def plan1520 : List Part :=
    [.cone 7 5, .cone 7 6, .cone 12 5, .cone 7 6, .mask 24 7 739 0x230200000110200020100200,
     .cone 6 5, .cone 6 5, .cone 9 5, .cone 7 6, .cone 9 6,
     .cone 7 5, .cone 8 6, .cone 10 5, .cone 8 6, .cone 10 5,
     .cone 9 6, .cone 9 11, .cone 9 11, .cone 6 6, .cone 13 5]

theorem lane1520 : Reach (lane 1337 815) (lane 1520 580) :=
  Table.reach (l:=plan1520) (by decide +kernel) (by decide +kernel)

private def plan1645 : List Part :=
    [.cone 7 6, .cone 8 6, .cone 8 6, .cone 7 6, .cone 13 5,
     .cone 11 5, .cone 9 6, .mask 15 6 476 0x302001020202000, .cone 7 6, .cone 7 6,
     .cone 9 6, .cone 8 6, .cone 8 6, .cone 8 6]

theorem lane1645 : Reach (lane 1520 580) (lane 1645 418) :=
  Table.reach (l:=plan1645) (by decide +kernel) (by decide +kernel)

private def plan1730 : List Part :=
    [.cone 8 5, .cone 10 7, .cone 5 4, .cone 9 7, .cone 8 7,
     .cone 9 6, .cone 10 6, .cone 8 6, .cone 9 6, .cone 9 6]

theorem lane1730 : Reach (lane 1645 418) (lane 1730 308) :=
  Table.reach (l:=plan1730) (by decide +kernel) (by decide +kernel)

private def plan1800 : List Part :=
    [.mask 27 7 273 0x302011101020020200000200200, .cone 11 6, .mask 25 6 224 0x3010200200200111110200000, .cone 7 6]

theorem lane1800 : Reach (lane 1730 308) (lane 1800 216) :=
  Table.reach (l:=plan1800) (by decide +kernel) (by decide +kernel)

private def plan1842 : List Part :=
    [.cone 9 5, .cone 7 6, .cone 8 6, .cone 7 6, .cone 11 6]

theorem lane1842 : Reach (lane 1800 216) (lane 1842 161) :=
  Table.reach (l:=plan1842) (by decide +kernel) (by decide +kernel)

private def plan1874 : List Part :=
    [.cone 8 8, .cone 10 5, .cone 7 6, .cone 7 6]

theorem lane1874 : Reach (lane 1842 161) (lane 1874 122) :=
  Table.reach (l:=plan1874) (by decide +kernel) (by decide +kernel)

private def plan1892 : List Part :=
    [.cone 11 5, .cone 7 6]

theorem lane1892 : Reach (lane 1874 122) (lane 1892 97) :=
  Table.reach (l:=plan1892) (by decide +kernel) (by decide +kernel)

private def plan1911 : List Part :=
    [.cone 13 5, .cone 6 6]

theorem lane1911 : Reach (lane 1892 97) (lane 1911 70) :=
  Table.reach (l:=plan1911) (by decide +kernel) (by decide +kernel)

private def plan1921 : List Part :=
    [.cone 10 5]

theorem lane1921 : Reach (lane 1911 70) (lane 1921 55) :=
  Table.reach (l:=plan1921) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Threshold
