import Rule30.QuickStopFourCycle

/-! The raw commands reach the marked head before the first
successful sample. On the productive negative orbit the same
observer makes moves forever with no successful sample. -/
namespace Rule30.Quick.Stop.Free.Port.Loop
open Rotor.Front.Pair.Compass.Queue
open CTS (next halted)
open Flare.Focus.Path (live)
open Four (elapsed)

def stop : Tape → Nat
  | .empty => 0
  | .single false => 1
  | .pair false _ => 2
  | .triple false false false => 3
  | .triple false _ true => 2
  | _ => 0

def Can (s : Tape) (i : Nat) := s=branch ∨ i≤stop s

variable (s : Tape) {i j : Nat}

theorem before (h : Can s j) (l : i≤j) : Can s i :=
  h.imp_right (Nat.le_trans l)

theorem prior (h : Can s (i+1)) :
    ¬halted (current s i) ∧ ¬target.marked (current s i) := by
  rcases h with rfl|l
  · exact alive i
  have z : stop s≤3 := by
    cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
    | triple a b c => cases a <;> cases b <;> cases c <;> decide
  have g : ∀ k : Fin 3,k.val<stop s →
      ¬halted (current s k.val) ∧ ¬target.marked (current s k.val) := by
    unfold halted Plan.Target.marked
    cases s with
    | empty => decide +kernel
    | single a => cases a <;> decide +kernel
    | pair a b => cases a <;> cases b <;> decide +kernel
    | triple a b c => cases a <;> cases b <;> cases c <;> decide +kernel
  exact g ⟨i,by omega⟩ l

theorem boundary :
    (target.marked (current s (stop s)) ↔ hot s=true) ∧
    (halted (current s (stop s)) ↔ hot s=false ∧ s≠branch) ∧
    (hot s=true → stamp s (stop s)<11*count s) := by
  unfold halted Plan.Target.marked
  cases s with
  | empty => decide +kernel
  | single a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel
  | triple a b c => cases a <;> cases b <;> cases c <;> decide +kernel

theorem liveTo (l : Can s i) : Flare.Focus.Path.live program (tape s) i :=
  fun _ j => (prior s (before s l j)).1

theorem earlier (h : i<j) (l : Can s j) : stamp s i<stamp s j :=
  Nat.mul_lt_mul_of_pos_left (Four.earlier (loaded s) rfl (liveTo s l) h) (by decide)

theorem commands (h : Can s (i+1)) :
    let q := clock s
    let u := elapsed program (tape s) i
    let v := elapsed program (tape s) (i+1)
    Four.parse q (q.row u) i (current s i).tape=true ∧
      (∀ t,Four.Move q [0,2] (q.row u) t ↔ t=v-u) ∧
      stamp s (i+1)=stamp s i+q.P*(v-u) ∧ 0<v-u :=
  repeatMoves s (liveTo s h)

theorem firstReport :
    (hot s=true ↔ Four.Report (clock s) [0,2] 0 (stop s) 0) ∧
    (∀ k<stop s,¬Four.Report (clock s) [0,2] 0 k 0) ∧
    (hot s=true ↔ ∃ k,Four.Report (clock s) [0,2] 0 k 0) := by
  have a := (boundary s).1.symm.trans (raw s (stop s)).symm
  refine ⟨a,fun k l e => (prior s (.inr l)).2 ((raw s k).mp e),?_,?_⟩
  · exact fun e => ⟨_,a.mp e⟩
  rintro ⟨k,h⟩
  by_cases b : s=branch
  · subst s
    exact False.elim ((alive k).2 ((raw branch k).mp h))
  apply Classical.byContradiction
  intro e
  have u := (boundary s).2.1.mpr ⟨Bool.eq_false_iff.mpr e,b⟩
  have l : stop s≤k :=
    Nat.le_of_not_gt (fun g => (prior s (.inr g)).2 ((raw s k).mp h))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [raw,current,Flare.Focus.Path.state,Flare.Focus.Path.plus] at h
  exact Rotor.Front.Pair.Compass.Queue.silent (p:=target) u n h

theorem correspondence :
    (alarm.eventually (start s) ↔ ∃ k,Four.Report (clock s) [0,2] 0 k 0) ∧
    (¬recovers (start s) ↔ ∃ k,Four.Report (clock s) [0,2] 0 k 0) :=
  ⟨(eventual s).trans (firstReport s).2.2,(live s).trans (firstReport s).2.2⟩

theorem silent : ¬alarm.eventually (start branch) ∧
    ∀ i,¬Four.Report (clock branch) [0,2] 0 i 0 :=
  ⟨fun h => Bool.false_ne_true ((eventual branch).mp h),
    fun i h => (alive i).2 ((raw branch i).mp h)⟩

end Rule30.Quick.Stop.Free.Port.Loop
