import Rule30.QuickIslandsRail

/-! Full physical execution. A plan may be infinite.
No comparison with an external clock is used by the detector. -/
namespace Rule30.Quick.Islands
open Decade (packed Rail)
open Seven.Mixer (Good)

def reg (P : Plan) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => (P k).next (reg P v k)

def row (P : Plan) (x : Nat) := packed (rail P 0) x

def seed (v : Bool) := (Seven.Sampler.front v 0).get 0

theorem loaded (v : Bool) : Good v (seed v) := by
  refine ⟨⟨0,by cases v <;> decide⟩,?_⟩
  cases v <;> decide +kernel

theorem sample (v : Bool) : seed v=if v then 0x9e8 else 0x2a8 := by
  cases v <;> decide +kernel

variable {P : Plan} {v : Bool} {u : Row}

theorem tick {i : Nat} (h : State (rail P i) v u) :
    State (rail P (i+1)) ((P i).next v) (run u 240) ∧
    (∀ t<240,watch.fires (run u t) ↔ (P i).report v=true ∧ t=77) ∧
    run u 60 7=(v ^^ (P i).first) := by
  rw [unroll] at h
  have a := step (P i).first (P i).second (r:=rail P (i+1)) h
  refine ⟨a.2.1,?_,a.2.2.read.1⟩
  intro t l
  rw [a.1 _ l,Op.report,Bool.and_eq_true,and_assoc]
  cases (v ^^ (P i).first) <;> simp

theorem at_slot (h : State (rail P 0) v u) (k : Nat) :
    State (rail P k) (reg P v k) (run u (240*k)) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.mul_succ,run_add,reg];exact (tick ih).1

theorem placed (P : Plan) (v : Bool) : State (rail P 0) v (row P (seed v)) :=
  ⟨_,loaded v,rfl⟩

theorem heads (h : State (rail P 0) v u) (k : Nat) :
    run u (240*k) 7=reg P v k ∧ run u (240*k) 9=reg P v k ∧
      run u (240*k+60) 7=(reg P v k ^^ (P k).first) := by
  have a := at_slot h k
  rw [run_add]
  exact ⟨a.read.1,a.read.2,(tick a).2.2⟩

theorem outputs (h : State (rail P 0) v u) (t : Nat) :
    watch.fires (run u t) ↔ ∃ k,(P k).report (reg P v k)=true ∧ t=240*k+77 := by
  have a (k e : Nat) (l : e<240) :
      watch.fires (run u (240*k+e)) ↔ (P k).report (reg P v k)=true ∧ e=77 := by
    rw [run_add]
    exact (tick (at_slot h k)).2.1 _ l
  constructor
  · intro y
    have b := (a (t/240) (t%240) (by omega)).mp (by rwa [Nat.div_add_mod] )
    exact ⟨_,b.1,by omega⟩
  rintro ⟨k,g,rfl⟩
  exact (a k 77 (by decide)).mpr ⟨g,rfl⟩

theorem report (P : Plan) (v : Bool) (t : Nat) :
    watch.fires (run (row P (seed v)) t) ↔
      ∃ k,(P k).report (reg P v k)=true ∧ t=240*k+77 :=
  outputs (placed P v) t

theorem west (P : Plan) (v : Bool) (k j : Nat) :
    run (row P (seed v)) (240*k) (-↑j)=rail P k j := by
  obtain ⟨y,_,q⟩ := at_slot (placed P v) k
  rw [q,Decade.west]

end Rule30.Quick.Islands
