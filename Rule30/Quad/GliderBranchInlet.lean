import Rule30.Quad.GliderTallyMachine
import Rule30.Quad.GliderTableConnect

/-! Convert the independent lookup selector to a timing marker.
Both possible output phases use the same 994 initial cells. -/
namespace Rule30.Quad.Glider.Branch
open Ruler Packet Plan.Packed
open Table (Cut Part Reach reach)

def header : Nat :=
  0x31ea85ce31999def55ed69fc9354637cf49773bb4029882cf1d0fd419daa4d5865856ce089c1c5691c51c9d539db3b7abf51d01e0cabc2b821526ddeb86417ba84477f51f1bb99ac75f6aeba6664d3a3e3055d997c006ba1d30cb0f195577ca1efb4c67129fdf132c8632fd99a407332bb02b65922d556eb3aafbc55

def inlet (q : Bool) : Cut :=
  ⟨76,994+Table.span q,join 1 994 header (Table.mark q)⟩

def outlet (q : Bool) : Cut :=
  ⟨76+(750+23*q.toNat),Tally.span q,Tally.head q⟩

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

private def start0 : List Part :=
  [.cone 3 3,.cone 7 6,.cone 11 6,.cone 9 6,.cone 10 6,.cone 10 6,
     .cone 7 6,.cone 6 5,.cone 6 6,.cone 7 6,.cone 9 5,.cone 7 6,
     .cone 14 5,.cone 7 6,.cone 7 6,.cone 12 7,.cone 9 5,.cone 14 5,
     .cone 8 6,.cone 7 6,.cone 9 6,.cone 7 6,.cone 9 5,.cone 7 6,
     .cone 7 5,.cone 13 5,.cone 11 9,.cone 10 7,.cone 13 10,.cone 8 4,
     .cone 13 11,.cone 8 5,.cone 12 5,.cone 7 6,.cone 9 5,.cone 8 6,
     .cone 8 6,.cone 13 5,.cone 9 6,
     .mask 16 6 543 0x3111111001110011,
     .cone 2 1,
     .mask 14 6 525 0x40200102002020,
     .cone 8 6,.cone 8 6,.cone 8 6,.cone 8 8,.cone 8 6,.cone 7 6,
     .cone 10 6,.cone 7 6,.cone 7 6,.cone 10 6,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 7 6,.cone 12 6,.cone 7 6,.cone 12 5,.cone 9 6,
     .cone 8 6,.cone 7 6,.cone 10 6,.cone 15 5,.cone 7 6,.cone 14 5,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 11 5,.cone 7 6,.cone 7 6,
     .cone 8 6,.cone 11 7,.cone 9 7,.cone 10 5,.cone 7 6,.cone 7 6,
     .cone 11 5,.cone 7 6,.cone 13 5,.cone 6 6,.cone 10 5,.cone 11 5]

theorem inlet0 : Reach (inlet false) (outlet false) :=
  reach (l:=start0) (by decide +kernel) (by decide +kernel)

private def start1 : List Part :=
  [.cone 6 5,.cone 7 6,.cone 9 6,.cone 9 6,.cone 13 5,.cone 11 9,
     .cone 10 7,.cone 13 10,.cone 8 4,.cone 13 11,.cone 10 6,.cone 12 6,
     .cone 7 6,.cone 9 6,.cone 10 6,.cone 10 6,.cone 11 5,.cone 10 6,
     .cone 11 10,.cone 8 6,.cone 8 6,.cone 11 5,.cone 7 6,.cone 8 8,
     .cone 5 4,.cone 8 8,.cone 7 6,.cone 6 4,.cone 13 8,.cone 7 4,
     .mask 13 6 660 0x3010201111111,
     .cone 7 6,.cone 7 6,.cone 9 5,.cone 7 6,.cone 8 6,.cone 7 6,
     .cone 8 6,.cone 8 6,.cone 7 6,.cone 11 5,.cone 8 6,.cone 9 6,
     .cone 7 6,.cone 11 6,.cone 7 6,.cone 8 6,.cone 8 6,.cone 8 6,
     .cone 7 6,.cone 7 6,.cone 7 6,.cone 9 6,.cone 10 6,.cone 14 5,
     .cone 7 6,.cone 9 6,.cone 8 6,.cone 10 8,.cone 6 2,.cone 12 7,
     .cone 10 5,.cone 7 6,.cone 12 6,.cone 8 7,.cone 10 6,.cone 10 5,
     .cone 5 4,.cone 14 10,.cone 6 6,.cone 8 5,.cone 9 6,.cone 7 7,
     .cone 9 6,.cone 9 6,.cone 9 6,.cone 10 6,.cone 7 6,.cone 9 6,
     .cone 8 6,.cone 8 6,.cone 8 7,.cone 15 11,.cone 6 5,.cone 7 4,
     .cone 6 5,.cone 14 9,.cone 1 1]

theorem inlet1 : Reach (inlet true) (outlet true) :=
  reach (l:=start1) (by decide +kernel) (by decide +kernel)

theorem launch (q : Bool) : Reach (inlet q) (outlet q) := by
  cases q
  · exact inlet0
  exact inlet1

end Rule30.Quad.Glider.Branch
