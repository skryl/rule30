import Rule30.CompassQueueFlareRunwayLiveCycle
import Rule30.CompassQueueFlareRunwayLiveWitness

/-! All actual commands until the first mark or exhaustion,
including every later generated cycle on the live branch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
open CTS (next halted)
open Focus.Path (state elapsed live)

def stop : Tape → Nat
  | .empty => 0
  | .pair false false => 2
  | _ => 1

def Can (s : Tape) (i : Nat) := s=branch ∨ i≤stop s

variable (s : Tape) {i j : Nat}

theorem before (h : Can s j) (l : i≤j) : Can s i :=
  h.imp_right (Nat.le_trans l)

theorem prior (h : Can s (i+1)) :
    ¬halted (current s i) ∧ ¬target.marked (current s i) := by
  rcases h with rfl|l
  · exact alive i
  have z : stop s≤2 := by
    cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
  have g : ∀ k : Fin 2,k.val<stop s →
      ¬halted (current s k.val) ∧ ¬target.marked (current s k.val) := by
    unfold halted Plan.Target.marked
    cases s with
    | empty => decide +kernel
    | single a => cases a <;> decide +kernel
    | pair a b => cases a <;> cases b <;> decide +kernel
  exact g ⟨i,by omega⟩ l

theorem boundary :
    (target.marked (current s (stop s)) ↔ date s<28644) ∧
    (halted (current s (stop s)) ↔ date s=28644 ∧ s≠branch) ∧
    (date s<28644 → stamp s (stop s)<date s) ∧
    date s≤28644 := by
  unfold halted Plan.Target.marked
  cases s with
  | empty => decide +kernel
  | single a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel

theorem liveTo (l : Can s i) : live program (tape s) i :=
  fun _ j => (prior s (before s l j)).1

theorem earlier (h : i<j) (l : Can s j) : stamp s i<stamp s j :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded s) rfl (liveTo s l) h) (by decide)

theorem commands (h : Can s (i+1)) :
    let q := clock s
    let u := elapsed program (tape s) i
    let v := elapsed program (tape s) (i+1)
    q.parse (q.row u) (3*i) (current s i).tape=true ∧
      (∀ t,q.RawMove [2,0] (q.row u) t ↔ t=v-u) ∧
      stamp s (i+1)=stamp s i+q.P*(v-u) ∧ 0<v-u :=
  repeatMoves s (liveTo s h)

theorem firstReport :
    (date s<28644 ↔ (clock s).RawReport [2,0] 1 (stop s) 0) ∧
    (∀ k<stop s,¬(clock s).RawReport [2,0] 1 k 0) ∧
    (date s<28644 ↔ ∃ k,(clock s).RawReport [2,0] 1 k 0) := by
  have a := (boundary s).1.symm.trans (report s (stop s)).symm
  refine ⟨a,fun k l e => (prior s (.inr l)).2 ((report s k).mp e),?_,?_⟩
  · exact fun e => ⟨_,a.mp e⟩
  rintro ⟨k,h⟩
  by_cases b : s=branch
  · subst s
    exact False.elim ((alive k).2 ((report branch k).mp h))
  apply Classical.byContradiction
  intro e
  have z := (boundary s).2.2.2
  have u := (boundary s).2.1.mpr ⟨by omega,b⟩
  have l : stop s≤k :=
    Nat.le_of_not_gt (fun g => (prior s (.inr g)).2 ((report s k).mp h))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [report,state,Focus.Path.plus] at h
  exact Queue.silent (p:=target) u n h

theorem alarmRaw : alarm.eventually (start s) ↔
    ∃ k,(clock s).RawReport [2,0] 1 k 0 :=
  (eventual s).trans (firstReport s).2.2

theorem silent : ¬alarm.eventually (start branch) ∧
    ∀ i,¬(clock branch).RawReport [2,0] 1 i 0 :=
  ⟨fun h => (Nat.lt_irrefl 28644) ((eventual branch).mp h),
    fun i h => (alive i).2 ((report branch i).mp h)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
