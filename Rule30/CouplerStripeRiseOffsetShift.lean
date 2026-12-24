import Rule30.CouplerStripeRiseOffsetClock

/-! Compare a program row to a time shift of the original seed. A
phase offset may point in either direction. Equality or the first
place of disagreement transfers exactly to every aligned visit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def frame (x : Row) (n : Nat) := right x (tick n)

def Aligned (x : Row) (a b : Nat) := frame x a=frame (Depth.base true) b

variable {x y : Row} {a b q s : Nat} {i j : Int}

theorem add (x : Row) (a b : Nat) : frame (frame x a) b=frame x (a+b) := by
  rw [frame,frame,frame,←Switch.Register.add,tick,tick,tick,Nat.mul_add]

theorem common (p : Pivot.Enabled x) (f : Pivot.Enabled y) :
    Shared (-14) x y := fun r e => (fixed p r e).trans (fixed f r e).symm

theorem exclusive (p : Diff x y i) (r : Diff x y j) : i=j := by
  by_cases f : i<j
  · exact False.elim (r.bit (p.east _ (by omega)))
  by_cases g : j<i
  · exact False.elim (p.bit (r.east _ (by omega)))
  omega

theorem rewind (p : Pivot.Enabled x) (f : Pivot.Enabled y)
    (d : Diff (frame x a) (frame y a) i) : Diff x y i := by
  have h : x≠y := by intro e;subst x;exact d.bit rfl
  obtain ⟨j,_,g⟩ := differ (common p f) h
  rwa [exclusive d (g.later (tick a))]

theorem inject (p : Pivot.Enabled x) (f : Pivot.Enabled y)
    (d : frame x a=frame y a) : x=y := by
  by_cases h : x=y
  · exact h
  obtain ⟨j,_,g⟩ := differ (common p f) h
  exact False.elim ((g.later (tick a)).bit (congrFun d j))

theorem comparison (x : Row) (s b a q : Nat) (l : s+b=a+q) :
    frame (frame x s) b=frame (frame x a) q := by rw [add,add,l]

theorem sameAt (p : Pivot.Enabled x) (d : Aligned x a b) (l : s+b=a+q) :
    frame x s=frame (Depth.base true) q := by
  unfold Aligned at d
  apply inject (shifted p s) (shifted Pivot.original q) (a:=b)
  change frame (frame x s) b=frame (frame (Depth.base true) q) b
  rw [comparison x s b a q l,d,add,add,Nat.add_comm b q]

theorem diffAt (p : Pivot.Enabled x) (d : Diff (frame x a) (frame (Depth.base true) b) i)
    (l : s+b=a+q) : Diff (frame x s) (frame (Depth.base true) q) i := by
  have e : Diff (frame (frame x a) q) (frame (frame (Depth.base true) b) q) i :=
    d.later (tick q)
  apply rewind (shifted p s) (shifted Pivot.original q) (a:=b)
  change Diff (frame (frame x s) b) (frame (frame (Depth.base true) q) b) i
  rw [comparison x s b a q l,comparison (Depth.base true) q b b q (Nat.add_comm q b)]
  exact e

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
