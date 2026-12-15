import Rule30.QuickStopBinaryCycle

/-! Two earlier misses, followed by a third marked phase.
The three productive tapes continue at all later commands. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Rotor.Front.Pair.Compass.Queue
open CTS (halted)

def stop : Tape → Nat
  | .empty => 0
  | .five false false false => 5
  | _ => 4

def Can (s : Tape) (i : Nat) := busy s=true ∨ i≤stop s

variable (s : Tape) {i j : Nat}

theorem before (h : Can s j) (l : i≤j) : Can s i :=
  h.imp_right (Nat.le_trans l)

theorem prior (h : Can s (i+1)) :
    ¬halted (current s i) ∧ ¬target.marked (current s i) := by
  rcases h with b|l
  · exact alive s b i
  have z : stop s≤5 := by
    cases s with
    | empty => decide
    | four b c => cases b <;> cases c <;> decide
    | five b c d => cases b <;> cases c <;> cases d <;> decide
  have g : ∀ k : Fin 5,k.val<stop s →
      ¬halted (current s k.val) ∧ ¬target.marked (current s k.val) := by
    unfold halted Plan.Target.marked
    cases s with
    | empty => decide +kernel
    | four b c => cases b <;> cases c <;> decide +kernel
    | five b c d => cases b <;> cases c <;> cases d <;> decide +kernel
  exact g ⟨i,by omega⟩ l

theorem boundary :
    (target.marked (current s (stop s)) ↔ hot s=true) ∧
    (halted (current s (stop s)) ↔ hot s=false ∧ busy s≠true) ∧
    (hot s=true → stamp s (stop s)<11*count s) := by
  unfold halted Plan.Target.marked
  cases s with
  | empty => decide +kernel
  | four b c => cases b <;> cases c <;> decide +kernel
  | five b c d => cases b <;> cases c <;> cases d <;> decide +kernel

theorem liveTo (l : Can s i) : Flare.Focus.Path.live program (tape s) i :=
  fun _ j => (prior s (before s l j)).1

theorem earlier (h : i<j) (l : Can s j) : stamp s i<stamp s j :=
  Binary.earlier (loaded s) rfl (liveTo s l) h

theorem commands (h : Can s (i+1)) :
    let q := clock s
    let u := stamp s i
    let v := stamp s (i+1)
    Binary.parse q 2 (q.row u) i (current s i).tape=true ∧
      (∀ t,Binary.Move q [0,2] (q.row u) t ↔ t=v-u) ∧ 0<v-u :=
  repeatMoves s (liveTo s h)

theorem firstReport :
    (hot s=true ↔ Binary.Report (clock s) [0,2] 0 (stop s) 0) ∧
    (∀ k<stop s,¬Binary.Report (clock s) [0,2] 0 k 0) ∧
    (hot s=true ↔ ∃ k,Binary.Report (clock s) [0,2] 0 k 0) := by
  have a := (boundary s).1.symm.trans (raw s (stop s)).symm
  refine ⟨a,fun k l e => (prior s (.inr l)).2 ((raw s k).mp e),?_,?_⟩
  · exact fun e => ⟨_,a.mp e⟩
  rintro ⟨k,h⟩
  by_cases b : busy s=true
  · exact False.elim ((alive s b k).2 ((raw s k).mp h))
  apply Classical.byContradiction
  intro e
  have u := (boundary s).2.1.mpr ⟨Bool.eq_false_iff.mpr e,b⟩
  have l : stop s≤k :=
    Nat.le_of_not_gt (fun g => (prior s (.inr g)).2 ((raw s k).mp h))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [raw,current,Flare.Focus.Path.state,Flare.Focus.Path.plus] at h
  exact Rotor.Front.Pair.Compass.Queue.silent (p:=target) u n h

theorem correspondence :
    (alarm.eventually (start s) ↔ ∃ k,Binary.Report (clock s) [0,2] 0 k 0) ∧
    (¬recovers (start s) ↔ ∃ k,Binary.Report (clock s) [0,2] 0 k 0) :=
  ⟨(eventual s).trans (firstReport s).2.2,(live s).trans (firstReport s).2.2⟩

theorem silent (h : busy s=true) :
    ¬alarm.eventually (start s) ∧ ∀ i,¬Binary.Report (clock s) [0,2] 0 i 0 := by
  have a (i : Nat) : ¬Binary.Report (clock s) [0,2] 0 i 0 :=
    fun r => (alive s h i).2 ((raw s i).mp r)
  refine ⟨?_,a⟩
  intro e
  obtain ⟨j,l⟩ := (correspondence s).1.mp e
  exact a j l

end Rule30.Quick.Stop.Free.Port.Pairs
