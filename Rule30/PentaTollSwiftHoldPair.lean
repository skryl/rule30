import Rule30.PentaTollSwiftHoldHead

/-! Every third slot finishes with an open eastern pickup.
The other two use ordinary protected flights to return both bits. -/
namespace Rule30.Penta.Toll.Swift.Hold
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Five (Held)
open Chart (Pair Label)
open Routing.Op (Pins)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

abbrev Program := Nat → Card
def fresh (j : Nat) := decide (j%3=0)
def face (p : Program) (j : Nat) := entry (fresh j) (p j).mode
def lead (p : Program) (j : Nat) := first (fresh j) (p j).mode
def dest (p : Program) (j : Nat) (a : Pair) :=
  if fresh (j+1) then Eye.launchState ((p j).next a)
  else face p (j+1) ((p j).next a,a.2)
def last (p : Program) (j : Nat) := (p j).mode.second.slot (dest p j)
def mid (p : Program) (j : Nat) (y : Row) :=
  (last p j).load (gate (if fresh (j+1) then Eye.flight y else Toll.flight y))
def load (p : Program) (j : Nat) (y : Row) :=
  (lead p j).load (gate (Toll.flight (mid p j y)))
def update (x : Row) (p : Program) (j : Nat) (a : Pair) : Pair :=
  ((p j).next a,if fresh (j+1) then new x else a.2)

variable {p : Program} {j n : Nat} {x y : Row} {a : Pair}

theorem closed (p : Program) (j : Nat) (a : Pair) : dest p j a≠2 := by
  rw [dest]
  split
  · exact (show ∀q,Eye.launchState q≠2 by decide) _
  rename_i z
  rw [face,Bool.eq_false_iff.mpr z]
  exact quiet _ _

theorem same (p : Program) (j : Nat) (g : Pins x n y) :
    Pins (load p j x) (length+n) (load p j y) := by
  have h : Pins (mid p j x) (69537+n) (mid p j y) := by
    rw [mid,mid]
    split
    · rw [show 69537+n=14912+(98+(54527+n)) by omega]
      exact (last p j).guard (gatePins (Eye.guard g))
    exact Toll.same _ g
  rw [show length+n=69537+(69537+n) by unfold length;omega]
  exact Toll.same _ h

theorem landing (h : Held x (mid p j y) ((p j).mode.second.addr a)) :
    Eye.Takes (drift x 10270 (-4740)) y (dest p j a) ∧
    Held (run x period) y
      (face p (j+1) ((p j).next a,if fresh (j+1) then Eye.channel x else a.2)) := by
  have b : Carries (last p j) ((p j).mode.second.addr a) (dest p j a) :=
    (p j).mode.second.carries (dest p j) a
  by_cases l : fresh (j+1)=true
  · rw [mid,if_pos l] at h
    have w := b (y:=gate (Eye.flight y)) h
    rw [dest,if_pos l] at w
    have z := egress (y:=Eye.flight y) w
    rw [more] at z
    rw [dest,if_pos l,if_pos l,face,l,cold]
    refine ⟨.inr ⟨(p j).next a,rfl,z⟩,?_⟩
    dsimp only
    exact Eye.arrival (x:=x) (y:=y) (q:=(p j).next a) z
  rw [mid,if_neg l] at h
  have f := b.round h
  rw [dest,if_neg l] at f
  rw [if_neg l]
  exact ⟨.inl (b.launch h),f⟩

structure Effect (x y : Row) (p : Program) (j : Nat) (a : Pair) : Prop where
  output : lights x=(p j).act.bits ((p j).admit a)
  launch : Eye.Takes (drift x 10270 (-4740)) (mid p j y) ((p j).mode.second.addr a)
  landing : Eye.Takes (drift (run x period) 10270 (-4740)) y (dest p j a)
  restored : Held (run x length) y (face p (j+1) (update x p j a))

theorem effect (h : Held x (load p j y) (face p j a)) : Effect x y p j a := by
  have w : Carries (lead p j) (face p j a) ((p j).mode.second.addr a) :=
    carries _ _ _
  have b : Held (run x period) (mid p j y) ((p j).mode.second.addr a) := w.round h
  have f := lamps (fresh j) (p j).mode a (y:=gate (Toll.flight (mid p j y))) h
  have r := Key.lamps (k:=(p j).mode.second) (d:=dest p j) (p:=a)
    (y:=gate (if fresh (j+1) then Eye.flight y else Toll.flight y)) b
  obtain ⟨u,g⟩ := landing (p:=p) (j:=j) (a:=a) b
  rw [Eye.channel,←run_add,←run_add] at g
  refine ⟨?_,.inl (w.launch h),u,g⟩
  rw [←(p j).output a,lights,Kind.bits,show 69545=period+8 by decide,run_add,f.1,f.2,r.2]

end Rule30.Penta.Toll.Swift.Hold
