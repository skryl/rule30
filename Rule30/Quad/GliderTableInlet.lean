import Rule30.Quad.GliderTableGate

/-! A two-cell input becomes the selection marker in two stages. -/
namespace Rule30.Quad.Glider.Table
open Ruler Packet Plan.Packed

def inlet : Nat :=
  0x5d9fb1a5672fa0616b556b821d14153f5bd8a3842c12460247d962763207aa8b8fe8fe3d091164e55cce54e615421742ec6d8ce24e902ad2ac99545d61a

def front (q : Bool) : Cut :=
  ⟨8,494,join 1 492 inlet (2+q.toNat)⟩

def tip (q : Bool) : Cut := ⟨366,28,mark q⟩

def small (q : Bool) : Cut :=
  ⟨0,2781,join 1 2753 track (mark q)⟩

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def front0Plan : List Part :=
    [.cone 3 2,
     .mask 28 7 458 0x3011020020230110002002002020,
     .cone 6 5,.cone 9 4,
     .mask 25 7 406 0x3020200020002002020200200,
     .cone 6 5,.cone 8 5,.cone 10 5,.cone 14 10,.cone 8 9,.cone 9 7,
     .cone 10 7,.cone 8 6,.cone 11 5,.cone 7 6,.cone 10 6,.cone 8 6,
     .cone 10 5,.cone 7 6,.cone 13 5,.cone 7 6,.cone 8 6,.cone 7 6,
     .cone 9 6,.cone 12 5,.cone 7 6,.cone 7 6,.cone 7 6,.cone 6 6,
     .cone 15 5,.cone 8 6,.cone 6 6,.cone 7 6,.cone 7 6,.cone 9 5,
     .cone 7 6,.cone 12 5,.cone 7 5]

theorem front0Pass : Reach (front false) (tip false) :=
  reach (l:=front0Plan) (by decide +kernel) (by decide +kernel)

private def front1Plan : List Part :=
    [.cone 3 3,
     .mask 29 7 454 0x23020020020020020000202000020,
     .mask 25 8 421 0x3002002000020202002000020,
     .cone 8 6,.cone 7 6,.cone 7 6,.cone 9 6,.cone 11 6,.cone 12 6,
     .cone 10 7,.cone 7 6,.cone 8 5,.cone 7 6,.cone 6 5,.cone 7 6,
     .cone 9 6,.cone 7 6,.cone 8 6,.cone 8 5,.cone 14 5,.cone 8 8,
     .cone 7 6,.cone 11 6,.cone 8 8,.cone 9 5,.cone 8 6,.cone 10 9,
     .cone 8 5,.cone 6 5,.cone 10 5,
     .mask 15 6 107 0x402002020101011,
     .cone 8 6,.cone 8 6,.cone 12 5,.cone 7 6,.cone 10 5,.cone 11 5]

theorem front1Pass : Reach (front true) (tip true) :=
  reach (l:=front1Plan) (by decide +kernel) (by decide +kernel)

private def small0Plan : List Part :=
    [.cone 9 6,.cone 12 6,.cone 7 6,.cone 11 5,.cone 13 9,
     .mask 34 6 2666 0x3020011302020110202000010200020000,
     .cone 10 5]

theorem small0Pass : Reach (small false) (joinZero) :=
  reach (l:=small0Plan) (by decide +kernel) (by decide +kernel)

private def small1Plan : List Part :=
    [.cone 9 6,.cone 12 6,.cone 9 6,.cone 15 10,.cone 10 6,.cone 18 11,
     .cone 10 6,.cone 7 6,.cone 11 7,.cone 6 6,.cone 10 6,.cone 7 7,
     .cone 8 6,.cone 6 5,.cone 5 5,
     .mask 76 8 2493 0x2000202001001110200202000002020020202020200002301000200020111111010020020000,
     .cone 5 2]

theorem small1Pass : Reach (small true) (joinOne) :=
  reach (l:=small1Plan) (by decide +kernel) (by decide +kernel)

end Rule30.Quad.Glider.Table
