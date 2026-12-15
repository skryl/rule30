import Rule30.Quad.GliderPulseTrace

/-! Intermediate cuts for the gain record and the final probe.
Each plan is a prefix or interval of a Tally crossing certificate.
The kernel checks the resulting shorter crossings independently. -/
namespace Rule30.Quad.Glider.Pulse
open Packet Ruler
open Tally (entry spot)
open Table (Part Reach)

def gainAt (q : Bool) (d n : Nat) : Table.Cut :=
  ⟨44+d,n,evolve (entry .gain q).raw d⟩

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def gain0Plan : List Part :=
    [.cone 3 3, .cone 7 6, .cone 11 6, .cone 9 6, .cone 10 6,
     .cone 10 6, .cone 7 6, .cone 6 5, .cone 6 6, .cone 7 6,
     .cone 9 5, .cone 7 6, .cone 14 5, .cone 7 6, .cone 7 6,
     .cone 12 7, .cone 10 6, .cone 11 6, .cone 12 6, .cone 8 6,
     .cone 8 6, .cone 7 6, .cone 8 6, .cone 10 6, .cone 15 5,
     .cone 14 5, .cone 7 6, .cone 7 6, .cone 8 6, .cone 8 6,
     .cone 12 6, .cone 9 6, .cone 7 6, .cone 10 6, .cone 11 6,
     .cone 8 6, .cone 8 6, .cone 10 6, .cone 8 6, .cone 8 6,
     .cone 12 6, .cone 3 2, .cone 10 7, .cone 6 6, .cone 10 5,
     .cone 7 5, .cone 12 9, .cone 6 6, .cone 7 5, .cone 11 7,
     .cone 7 6, .cone 8 6, .cone 9 6, .cone 9 6, .cone 10 6,
     .cone 7 6, .cone 9 6, .cone 8 6, .cone 8 6, .cone 8 7,
     .cone 15 11, .cone 9 5, .cone 7 6, .cone 9 5, .cone 11 8]

theorem gain0 : Reach (entry .gain false) (gainAt false 574 1801) :=
  Table.reach (l:=gain0Plan) (by decide +kernel) (by decide +kernel)

private def gain1Plan : List Part :=
    [.cone 5 3, .mask 38 8 2502 0x20204010101100020020020111010110200020, .cone 6 5, .cone 7 5, .cone 9 4,
     .mask 26 9 2441 0x35010200202020200000020000, .cone 6 6, .cone 7 5, .cone 7 6, .mask 19 6 2393 0x3020020020101020000,
     .cone 8 6, .cone 9 6, .cone 9 6, .cone 10 5, .cone 7 6,
     .cone 9 6, .cone 8 6, .cone 9 6, .cone 11 5, .cone 9 6,
     .cone 10 6, .cone 10 5, .cone 7 6, .cone 8 6, .cone 9 6,
     .cone 14 11, .cone 7 7, .cone 17 9, .cone 6 5, .cone 10 5,
     .cone 9 5, .mask 27 9 2096 0x350020200002020002000020000, .cone 5 4, .mask 20 8 2067 0x30201113020020020000, .cone 8 6,
     .cone 9 5, .cone 12 5, .mask 49 9 1964 0x2401020000200020011111302020020201102000200200000, .cone 7 6, .cone 9 6,
     .cone 11 6, .cone 7 6, .cone 9 6, .cone 7 6, .cone 9 6,
     .cone 8 6, .cone 8 6, .cone 13 5, .cone 9 6, .cone 8 6,
     .cone 8 6, .cone 16 9]

theorem gain1 : Reach (entry .gain true) (gainAt true 585 1792) :=
  Table.reach (l:=gain1Plan) (by decide +kernel) (by decide +kernel)

private def probe352Plan : List Part :=
    [.mask 47 11 2348 0x35002002020000200000011002020200020100200010020, .cone 6 6, .cone 9 5, .cone 8 5, .cone 9 5,
     .cone 7 5, .cone 7 6, .cone 10 7, .cone 7 6, .cone 7 6,
     .cone 11 6, .cone 9 6, .cone 10 6, .cone 10 6, .cone 12 5,
     .cone 7 6, .cone 8 9, .cone 7 7, .cone 7 6, .cone 6 6,
     .cone 15 5, .cone 8 6, .cone 6 6, .cone 7 6]

theorem probe352 : Reach (spot probe 112 2410) (spot probe 352 2099) :=
  Table.reach (l:=probe352Plan) (by decide +kernel) (by decide +kernel)

private def probe1278Plan : List Part :=
    [.cone 7 6, .cone 8 6, .mask 47 9 1067 0x50200020020020113020000200100110200020020000000, .cone 7 5, .cone 7 6,
     .cone 8 5, .cone 10 5, .cone 12 5, .cone 7 6, .cone 9 5,
     .mask 75 11 888 0x211101110201102020002000002020110000200202301020200010202002500002002000000]

theorem probe1278 : Reach (spot probe 1081 1148) (spot probe 1278 888) :=
  Table.reach (l:=probe1278Plan) (by decide +kernel) (by decide +kernel)

private def probe1409Plan : List Part :=
    [.cone 8 6, .cone 8 6, .cone 7 6, .cone 7 4, .cone 7 5,
     .cone 11 8, .cone 7 6, .cone 8 6, .cone 7 6, .cone 8 6,
     .cone 7 6, .cone 7 6, .cone 8 5, .cone 11 5, .cone 7 6,
     .cone 13 5]

theorem probe1409 : Reach (spot probe 1278 888) (spot probe 1409 718) :=
  Table.reach (l:=probe1409Plan) (by decide +kernel) (by decide +kernel)

private def probe1502Plan : List Part :=
    [.cone 7 6, .cone 8 6, .cone 7 6, .cone 9 6, .cone 12 5,
     .cone 7 6, .cone 7 6, .cone 7 6, .cone 6 6, .cone 15 5,
     .cone 8 6]

theorem probe1502 : Reach (spot probe 1409 718) (spot probe 1502 596) :=
  Table.reach (l:=probe1502Plan) (by decide +kernel) (by decide +kernel)

private def probe1569Plan : List Part :=
    [.cone 6 6, .cone 7 6, .cone 7 6, .cone 9 5, .cone 7 6,
     .cone 12 6, .cone 3 2, .cone 10 7, .cone 6 5]

theorem probe1569 : Reach (spot probe 1502 596) (spot probe 1569 511) :=
  Table.reach (l:=probe1569Plan) (by decide +kernel) (by decide +kernel)

private def probe1615Plan : List Part :=
    [.cone 9 5, .cone 6 5, .cone 8 5, .cone 7 6, .cone 7 6,
     .cone 9 6]

theorem probe1615 : Reach (spot probe 1569 511) (spot probe 1615 452) :=
  Table.reach (l:=probe1615Plan) (by decide +kernel) (by decide +kernel)

private def probe1697Plan : List Part :=
    [.cone 7 5, .cone 7 6, .cone 8 6, .cone 9 6, .cone 9 6,
     .cone 10 6, .cone 7 6, .cone 9 6, .cone 8 6, .cone 8 6]

theorem probe1697 : Reach (spot probe 1615 452) (spot probe 1697 347) :=
  Table.reach (l:=probe1697Plan) (by decide +kernel) (by decide +kernel)

private def probe1756Plan : List Part :=
    [.cone 8 7, .cone 15 11, .cone 9 5, .cone 7 6, .cone 9 5,
     .cone 11 8]

theorem probe1756 : Reach (spot probe 1697 347) (spot probe 1756 271) :=
  Table.reach (l:=probe1756Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Pulse
