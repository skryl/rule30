import Rule30.CompassGrowthCounterRaceSumAdjust

/-!
Instruction relation for each actual decision, every
carry, all transferred units and every correction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
open Stop (detector)
open Beacon (Task)

def correction (p m y i : Nat) := visit p (lastX m y+1+i)

inductive Rel (p : Nat) : State p → Row → Prop where
  | first (x y i : Nat) (a : i≤p) (b : i≤x) :
      Rel p (test p i (x-i) y) (run (board p x (plan y)) (beginAt i))
  | down {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (i : Nat) (b : i≤y) :
      Rel p (drain p y i) (run z (visit p (m+i)))
  | upX {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (i : Nat) (b : i<y) (c : (i+1)%13=0) :
      Rel p (extra p y i) (run z (visit p (m+i)+1))
  | reload {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y) (q : hit (phase y)=false) (i : Nat) (b : i≤y/13) :
      Rel p (back p y i) (run z (date p m y i))
  | upY {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y) (q : hit (phase y)=false) (i : Nat) (b : i<y/13) :
      Rel p (give p y i) (run z (date p m y i+1))
  | tune {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y/13) (q : hit (phase y)=false) (i : Nat) (b : i<width y) :
      Rel p (Sum.tune p y i) (run z (correction p m y i))
  | stop (x y : Nat) {z : Row} (a : detector.eventually z) : Rel p (done p x y) z
  | more {z : Row} (h : Held z 6) : Rel p (bonus p) (run z 1)
  | growth (s : Task) (z : Row) (h : Visit s z) : Rel p (late p s) z

def Move {p : Nat} (c : State p) (z : Row) :=
  ∃ d : Nat,0<d ∧ Rel p c (run z d) ∧ ∀ i<d,¬detector.fires (run z i)

variable {p s m y i x u v : Nat} {r : Option (Fin 13)} {z : Row}

theorem between {c : State p} (l : u<v) (f : Rel p c (run z v))
    (b : ∀ t,u≤t → t<v → ¬detector.fires (run z t)) : Move c (run z u) := by
  refine ⟨v-u,by omega,?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le (by omega)];exact f
  intro t h
  rw [←run_add];exact b _ (by omega) (by omega)

theorem Pass.move (a : Pass p s m y r z) {c : State p}
    (l : s≤u) (b : u<v) (g : v≤finish p (m+y)+1)
    (f : Rel p c (run z v)) : Move c (run z u) :=
  between b f (fun _ _ _ => a.safe (by omega) (by omega))

theorem Pass.continue (a : Pass p s m y r z) {c : State p}
    (q : hit (phase y)=false) (l : s≤u) (b : u<v) (g : v≤visit p (origin m y))
    (f : Rel p c (run z v)) : Move c (run z u) :=
  between b f (fun _ _ _ => a.dark q (by omega) (by omega))

theorem Pass.hot (a : Pass p s m y r z) (b : hit (phase y)=true) :
    detector.eventually (run z (finish p (m+y)+1)) := by
  have f := a.stage.exit ((flag a.stage.room.1 y).trans b)
  have g := a.stage.roomFor a.stage.bound
  rw [←run_add,←Nat.add_assoc,gap_end (by omega)] at f
  exact f

theorem downRead (a : Pass p s m y r z) (b : i≤y) :
    let w := run z (visit p (m+i))
    zero w=decide (i=y) ∧ (i=y → stop w=hit (phase i)) := by
  have h := a.stage.roomFor (i:=m+i) (by omega)
  have g := a.stage.raw (i:=m+i) (by omega) (by omega)
  rw [tickAt,←run_add,Nat.add_sub_of_le (by omega)] at g
  exact ⟨g.1.trans (by simp),fun _ => ((g.2.2 (by omega)).1).trans (flag a.stage.room.1 i)⟩

def fromDrain (p y i : Nat) (w : Row) : State p :=
  if zero w then (if i=0 then bonus p else
    if stop w then done p (i/13) 0 else back p i 0)
  else if (i+1)%13=0 then extra p y i else drain p y (i+1)

theorem fromY (a : Pass p s m y r z) (b : i≤y) :
    Two.step (program p) (drain p y i)=fromDrain p y i (run z (visit p (m+i))) := by
  have f := downRead a b
  simp only [down_step _ _ _ b,fromDrain,f.1,decide_eq_true_eq]
  by_cases e : i=y
  · rw [if_pos e,if_pos e,f.2 e]
  rw [if_neg e,if_neg e]

def branchX (p i x y : Nat) (z : Row) : State p :=
  if z 13 then (if step z 7 then drain p y 0 else done p 0 y)
  else if step z 7 then done p (x-1) y else test p (i+1) (x-1) y

variable {p x y i : Nat}

theorem fromX (a : i≤p) (b : i≤x) :
    Two.step (program p) (test p i (x-i) y)=
      branchX p i (x-i) y (run (board p x (plan y)) (meet i)) := by
  have f := compareRead (plan y) a b
  have v : (idx p i).val=i := Nat.min_eq_left a
  rw [branchX,f.1,f.2.1]
  simp only [Two.step,test,program,v]
  by_cases e : i=x
  · subst i
    simp [drain,done]
    split <;> rfl
  simp [e,done,show x-i≠0 by omega]
  split <;> rfl


def route (p y i : Nat) (w : Row) (cap : Int) :=
  if debit p w cap then give p y i else if i=0 then bonus p else tune p y 0

theorem direct (a : Pass p s m y r z) (q : hit (phase y)=false)
    (e : i≤y/13) {cap : Int} (g : edge p+↑(date p m y i)≤cap) :
    Two.step (program p) (back p y i)=route p y i (run z (date p m y i)) cap := by
  simp only [back_step _ e,route,readDebit a q e g,decide_eq_true_eq]
  by_cases u : i=y/13
  · rw [if_pos u,if_neg (by omega : ¬i<y/13)]
  rw [if_neg u,if_pos (by omega : i<y/13)]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
