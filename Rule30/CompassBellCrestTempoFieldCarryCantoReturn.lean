import Rule30.CompassBellCrestTempoFieldCarryCantoStrike

/-! At an occupied contact the next selector is the XNOR of the independently changed tap values. Both single interventions also extinguish the Mast spatial detector permanently. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


variable {r : Nat → Row} {n t u k : Nat} {s : Bool}

theorem earlier (r : Nat → Row) (e f : Bool) (l : t≤u) : trial r u e f t=r t :=
  if_pos l

theorem next (r : Nat → Row) (u : Nat) (e f : Bool) : trial r u e f (u+1)=firstRow r u e := by
  rw [trial,if_neg (by omega),if_pos rfl]

theorem firstView (r : Nat → Row) (u : Nat) (e : Bool) :
    view (firstRow r u e) (-8722)=Rule30.step (press (view (r u) (-8722)) 2 e) :=
  restartAt r u e false

theorem unchanged (h : Alto.Covered r n true) (k : Nat) (e f : Bool) :
    let u := day n k
    let z := trial r u e f
    z u (-8720)=true ∧ z (u+1) (-8722)=true ∧ z (u+1) (-8728)=true := by
  dsimp only
  have p := hot h k
  have g := start p e false
  have a := g.2 0 (by decide)
  have b := g.1 5
  rw [earlier _ _ _ (by omega),next]
  refine ⟨(Alto.fixed p 2 (by decide)).trans (by decide),?_,?_⟩
  · have d : view (firstRow r (day n k) e) (-8722) 0=true := by
      rw [firstView]
      exact a.trans (by cases e <;> decide)
    exact d
  have d : view (firstRow r (day n k) e) (-8722) (-6)=true := by
    rw [firstView]
    exact b.trans (by decide)
  exact d

theorem feedback (h : Alto.Covered r n true) (k : Nat) (e f : Bool) :
    trial r (day n k) e f (day n k+5) (-8720)=Recur.result (!e) (!f) := by
  have a := (advance (hot h k) e f (t:=4) (by decide)).2
  have g := a 2 (Nat.lt_of_lt_of_le (by decide : 2<13) (safe e f ⟨4,by decide⟩).1)
  rw [←past r (day n k) e f (by decide)] at g
  exact g.trans (by cases e <;> cases f <;> decide +kernel)

theorem repeated (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : day n k+18≤t) :
    Mast.State false (view (cut r (day n k) e t) (-8722)) (clock n t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [cut,show day n k+18+i=day n k+1+(17+i) by omega,
    past _ _ _ _ (by omega),run_add,
    show clock n (day n k+1+(17+i))=(7+i)%14 by
      have a := startPhase n k
      have b := rises n k
      unfold clock Alto.phase origin at *;omega]
  exact forever (enters (hot h _) e) (by decide) i

theorem veto (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : day n k+18≤t) :
    ¬Mast.detector.fires (view (cut r (day n k) e t) (-8722)) := by
  rw [(repeated h k e l).hit (by unfold clock Alto.phase;omega)]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
