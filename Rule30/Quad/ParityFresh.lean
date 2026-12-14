import Rule30.Quad.ParitySites

/-!
After a silent visit the following visit reads site 15. At a positive
visit after the first, changing just site 8 eleven ticks earlier
always suppresses the report. Thus every two adjacent visits include
a direct test above site 7, regardless of the parity trajectory.
-/
namespace Rule30.Quad.Parity.Choice
open Compact (AtRead processor alarm)
open Station (Ready)
open Motion (Left)
open Center.Cycle (Member mask)
open Center.Masks (repeatBlock)

private def first24 := Motion.words 24 0x17fff5 0
private def last11 := Motion.words 11 0x7e0 0x1f
private def test8 := Motion.scan 13 (mask 13 false false) last11 ||| hits 13 7 last11 true

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem positive8 (b : Bool) :
    ReturnMemory.outgoing b &&& Motion.scan 13 test8 first24=ReturnMemory.outgoing b :=
  by decide +revert +kernel

variable {x : Row} {b : Bool} {a n t d j : Nat}

def Sensitive (x : Row) (t d j : Nat) :=
  d≤t ∧ Pair (run x t) (run (toggle (run x (t-d)) ↑j) d)

private def wireEnd := Adapter.entry (Compact.driver.run Compact.plan)

private theorem at8 (h : Ready x processor b) (r : alarm.fires (run x 35)) :
    Sensitive x 35 11 8 := by
  have z := h.left
  rw [←Station.fixed] at z
  have s : Left x 0 (Motion.code (Motion.code wireEnd last11) first24) := z
  have p : Left (run x 24) 0 (Motion.code wireEnd last11) ∧
      Member (run x 24) 0 13 test8 :=
    s.execute (by decide : 0<13) (Motion.restrict h.data (positive8 b))
  rcases either p.2 with u|u
  · have m : Member (run (run x 24) 11) 0 13 (mask 13 false false) :=
      (p.1.execute (by decide : 0<13) u).2
    have e : (Center.Reverse.word (run x 35) (0+1) 13).testBit 0=run x 35 1 := by
      simpa using Center.word_bit (run x 35) (0+1) (show 0<13 by decide)
    rw [←run_add,show 24+11=35 by decide,Member,mask,if_neg (by decide),
      if_neg (by decide),Center.Masks.zeroes_bit (by decide) (Center.Reverse.short _ _ _),
      e,(Compact.fires.mp r).2] at m
    contradiction
  have k : Member (run x 24) 0 13 (both 13 7 last11) := by
    rw [Member,both,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inr u
  have q := sound p.1 (by decide : 7<13) k
  rw [show last11.length=11 by rfl,←run_add,show 24+11=35 by decide,
    show (1:Int)+↑(7:Nat)=↑(8:Nat) by decide] at q
  exact ⟨by decide,q⟩

theorem Sensitive.shift (k : Nat) (h : Sensitive (run x k) t d j) :
    Sensitive x (k+t) d j := by
  obtain ⟨le,e⟩ := h
  rw [←run_add,←run_add,show k+(t-d)=k+t-d by omega] at e
  exact ⟨by omega,e⟩

theorem fires8 (r : alarm.fires (run (seed a) (date (n+1)))) :
    Sensitive (seed a) (date (n+1)) 11 8 := by
  have p := (signal a n).2.2
  rw [show date (n+1)=n*272+238+35 by unfold date;omega] at r ⊢
  rw [run_add] at r
  exact Sensitive.shift _ (at8 p r)

theorem tapSensitive {y : Row} (g : Tap.Window y) : Sensitive y 19 19 15 := by
  have k : Tap.Window (toggle y 15) := g.replace (by
    intro i hi
    rw [toggle,Fresh.assign,if_neg (by omega)])
  rw [Sensitive,Nat.sub_self,show run y 0=y by rfl,show ((15:Nat):Int)=15 by decide]
  refine ⟨by decide,g.read.1,k.read.1,?_⟩
  change run (toggle y 15) 19 1=(!(run y 19 1))
  rw [k.read.2,g.read.2,toggle,Fresh.assign,if_pos rfl]

theorem quiet15 (r : quiet a n) :
    Sensitive (seed a) (date (n+1)) 19 15 := by
  let y := run (seed a) (n*272+254)
  have g : Tap.Window y := (transfer r).1
  rw [show date (n+1)=n*272+254+19 by unfold date;omega]
  exact Sensitive.shift _ (tapSensitive g)

theorem each (a n : Nat) :
    Sensitive (seed a) (date (n+1)) 15 7 ∨
    Sensitive (seed a) (date (n+1)) 10 5 ∨
    Sensitive (seed a) (date (n+1)) 3 4 := by
  rw [show date (n+1)=n*272+238+35 by unfold date;omega]
  rcases choose (signal a n).2.2 with k|k|k
  · left;exact Sensitive.shift _ ⟨by decide,k⟩
  · right;left;exact Sensitive.shift _ ⟨by decide,k⟩
  right;right;exact Sensitive.shift _ ⟨by decide,k⟩

theorem adjacent (a n : Nat) :
    Sensitive (seed a) (date (n+1)) 11 8 ∨
    Sensitive (seed a) (date (n+2)) 19 15 := by
  by_cases r : alarm.fires (run (seed a) (date (n+1)))
  · exact Or.inl (fires8 r)
  exact Or.inr (quiet15 r)

end Rule30.Quad.Parity.Choice
