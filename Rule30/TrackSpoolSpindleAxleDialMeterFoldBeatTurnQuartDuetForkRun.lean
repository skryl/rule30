import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetFork

/-!
Every branch of the moving sign, including both initial signs.
All dates and sites are independent of the value.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
open Ruler (frame)
set_option maxRecDepth 5300
set_option maxHeartbeats 2300000

def date (k : Nat) := 14+2*k
def site (k : Nat) : Int := -4-2*↑k
def rotate (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => !(rotate b k)
def sign (b : Bool) (k : Nat) := rotate (!b) k
def visit (b : Bool) (k : Nat) := Rule30.run (Trail.row b) (date k)

theorem opposite (b : Bool) (k : Nat) : rotate (!b) k=(!rotate b k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rotate,rotate,ih]

theorem rotate_add (b : Bool) (i k : Nat) :
    rotate b (i+k)=rotate (rotate b i) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,rotate,ih,rotate]

theorem At.after {x : Row} {a : Int} {b m : Bool} (h : At x a b m) (k : Nat) :
    At (Rule30.run x (2*k)) (a-2*↑k) (rotate b k) (if k=0 then m else rotate b k) := by
  induction k with
  | zero => simpa [rotate,Rule30.run] using h
  | succ k ih =>
    have e := ih.next
    rw [Nat.mul_succ,run_add,rotate,if_neg (Nat.succ_ne_zero k),
      show a-2*↑(k+1)=a-2*↑k-2 by omega]
    exact e

theorem At.future {x : Row} {a : Int} {b m : Bool} (h : At x a b m) (k : Nat) :
    Output (Rule30.run x (2*k)) (a+8-2*↑k) (rotate b k) := by
  rw [show a+8-2*↑k=a-2*↑k+8 by omega]
  exact (h.after k).output

theorem ready (b : Bool) (k : Nat) :
    At (visit b k) (site k-8) (sign b k) (sign b k) := by
  have h := (launch b).after k
  have e : (if k=0 then !b else rotate (!b) k)=rotate (!b) k := by
    split
    · subst k;rfl
    rfl
  rw [e,←run_add,show (-12:Int)-2*↑k=site k-8 by unfold site;omega] at h
  exact h

theorem fork (b : Bool) (k : Nat) : Output (visit b k) (site k) (sign b k) := by
  have h := (ready b k).output
  rwa [Int.sub_add_cancel] at h

theorem used (b : Bool) (k : Nat) :
    let x := visit b k
    let y := visit b (k+1)
    let i := site k
    let z := Rule30.run x 1
    y (site (k+1))=(!x i) ∧ z (i+1)=y (site (k+1)) ∧
    z i=true ∧ z (i+2)=false ∧ y (i+1)=(z i ^^ z (i+1)) ∧ y (i+1)=x i ∧
    Trail.Used x i (y (site (k+1))) := by
  obtain ⟨p,_,u,r,d,f,g,w⟩ := fork b k
  dsimp only
  rw [show visit b (k+1)=Rule30.run (visit b k) 2 by
    unfold visit date;rw [←run_add,Nat.mul_succ,←Nat.add_assoc],
    show site (k+1)=site k-2 by unfold site;omega,u,p,r,d,g]
  exact ⟨rfl,rfl,rfl,f,by simp,rfl,w⟩

theorem independent (b : Bool) :
    Trail.row b 4=b ∧ ∀i,i≠4 → Trail.row b i=Trail.row (!b) i := by
  refine ⟨(Trail.start b).pins.2.2.1,?_⟩
  intro i l
  by_cases a : i<2 ∨ 8<i
  · exact free _ _ _ _ a
  obtain ⟨h,g,_,u,d,q,v⟩ := (Trail.start b).pins
  obtain ⟨h',g',_,u',d',q',v'⟩ := (Trail.start (!b)).pins
  rcases (by omega : i=2 ∨ i=3 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.trans h'.symm
  · exact g.trans g'.symm
  · exact u.trans u'.symm
  · exact d.trans d'.symm
  · exact q.trans q'.symm
  exact v.trans v'.symm

theorem sameOrbit (b : Bool) (k j : Nat) :
    Output (visit b k) (site k) (sign b k) ∧
    let x := atTime (Trail.row b) j
    let y := atTime (Trail.row b) (j+1)
    let z := atTime (Trail.row b) (j+2)
    y 4=(!x 4) ∧ acc z=signed (y 4) (acc y) ∧ acc z≠signed (x 4) (acc y) :=
  ⟨fork _ _,consumes (Trail.start b) (Trail.live b).1 (Trail.live b).2 j⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Fork
