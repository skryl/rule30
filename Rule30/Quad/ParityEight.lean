import Rule30.Quad.ParityInfinite

/-!
The two-visit guarantee can always use the same site. Site 8 works
eleven ticks before each positive read and seven ticks before every
read following a silent one.
-/
namespace Rule30.Quad.Parity.Choice
open Compact (AtRead processor alarm)
open Station (Ready)
open Motion (Left)
open Center.Cycle (Member mask)

private def first12 := Motion.words 12 0x17 0xf00
private def last7 := Motion.words 7 0x7e 0x1
private def wire8 := Adapter.entry (Compact.driver.run Compact.plan)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem test (b : Bool) :
    Tap.group b &&& Motion.scan 15 (both 15 7 last7) first12=Tap.group b :=
  by decide +revert +kernel

variable {x : Row} {b : Bool} {a n d j t : Nat}

theorem seven (h : Tap.Window x) : Sensitive x 19 7 8 := by
  have s : Left x 0 (Motion.code (Motion.code wire8 last7) first12) := h.left
  have p : Left (run x 12) 0 (Motion.code wire8 last7) ∧
      Member (run x 12) 0 15 (both 15 7 last7) :=
    s.execute (by decide : 0<15) (Motion.restrict (Tap.member h) (test _))
  have q := sound p.1 (by decide : 7<15) p.2
  rw [show last7.length=7 by rfl,←run_add,show 12+7=19 by decide,
    show (1:Int)+↑(7:Nat)=↑(8:Nat) by decide] at q
  exact ⟨by decide,q⟩

theorem quiet8 (r : quiet a n) :
    Sensitive (seed a) (date (n+1)) 7 8 := by
  rw [show date (n+1)=n*272+254+19 by unfold date;omega]
  exact Sensitive.shift _ (seven (transfer r).1)

theorem fixed (a n : Nat) :
    Sensitive (seed a) (date (n+1)) 11 8 ∨
    Sensitive (seed a) (date (n+2)) 7 8 := by
  by_cases r : alarm.fires (run (seed a) (date (n+1)))
  · exact Or.inl (fires8 r)
  exact Or.inr (quiet8 r)

end Rule30.Quad.Parity.Choice
