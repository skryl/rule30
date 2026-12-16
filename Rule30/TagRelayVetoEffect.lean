import Rule30.TagRelayVetoFixedEdit

/-! Observable effects of all three kinds of interventions, with
the original tape as the sole data argument of the encoder. -/
namespace Rule30.TagRelay.Veto.Prefix
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Pins (date)
open QueueVeto (place trial)
open Serial (finalDetector)

variable {x : Row} {r s n k : Nat} {a b c d v : Bool}

theorem Ready.difference (g : Ready x r s n a b) (e : Enabled r s a b k v c d)
    (l : k<n) (t : Nat) :
    edit x k v t sensor≠run x t sensor ↔
      ∃m,k<m ∧ trial r s<m ∧ m≤n ∧ t=78+mark m ∧ alert a b≠alert c d := by
  by_cases h : t<78
  · rw [edit,if_pos (by unfold event;omega)]
    exact iff_of_false (fun w => w rfl) (by rintro ⟨_,_,_,_,rfl,_⟩;omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [shifted,run_add x 78,Head.edited,(g.changed e l).history.compare (Stock.Ready.history g)]
  apply exists_congr
  intro m
  rw [track,labels,ne_eq,flagged,Nat.add_left_cancel_iff]
  by_cases f : m≤k
  · by_cases z : trial r s<m <;> simp [z,f,flagged,show ¬k<m by omega]
  rw [if_neg f,flagged]
  cases alert a b <;> cases alert c d <;> simp <;> omega

theorem independent (r s q : Nat) (a b v : Bool) :
    let x := (encode q).row (seed r s a b)
    run x (event (place r)) 1184=a ∧ run x (event (spare r s)) 1184=b ∧
    run x (event (trial r s)) 1184=alert a b ∧
    edit x (place r) v (event (trial r s)) 1184=alert v b ∧
    edit x (spare r s) v (event (trial r s)) 1184=alert a v := by
  have h := bounds r s
  have g := installed r s (done r s+q) a b
  have l : trial r s<done r s+q := by unfold done;omega
  have u : place r<trial r s := by unfold trial;omega
  have z : spare r s<trial r s := by unfold trial;omega
  rw [actual]
  refine ⟨(g.read (by omega)).trans ?_,(g.read (by omega)).trans ?_,(g.read l).trans ?_,
    (g.future (first _ _ _ _ _) u l).trans ?_,(g.future (second _ _ _ _ _) z l).trans ?_⟩
  · rw [Veto.actual _ _ _ _ (by omega),if_pos rfl]
  · rw [Veto.actual _ _ _ _ (by omega),if_neg (by omega),if_pos rfl]
  all_goals rw [(before _ _ _ _).done,(atTest _ _).1]

theorem forceReport (r s q : Nat) (b v : Bool) (t : Nat) :
    let x := (encode q).row (seed r s (!b) b)
    let n := done r s+q
    let z := edit x (trial r s) v
    (detector.fires (z t) ↔ ∃m,trial r s<m ∧ m≤n ∧ t=date m ∧ v=true) ∧
    (Permit.heard z t ↔ detector.fires (z t)) ∧
    (finalDetector.fires (z t) ↔ t=date n ∧ v=true) ∧
    (Stock.long z t ↔ finalDetector.fires (z t)) ∧
    (z t sensor≠run x t sensor ↔ ∃m,trial r s<m ∧ m≤n ∧ t=78+mark m ∧ b≠v) := by
  have g := installed r s (done r s+q) (!b) b
  have e := @generated r s b v
  have l : trial r s<done r s+q := by unfold done;omega
  have z := g.shortEdit e l t
  have f := g.lastEdit e l (by omega) t
  rw [actual]
  refine ⟨z.1.trans ?_,z.2.trans z.1.symm,f.1.trans ?_,f.2.trans f.1.symm,(g.difference e l t).trans ?_⟩
  · apply exists_congr
    intro m
    by_cases h : m≤trial r s
    · simp [show ¬trial r s<m by omega]
    simp [h,alert,and_left_comm,and_comm,and_assoc]
  · simp [alert]
  simp [alert]

theorem quench (r s q u : Nat) (b : Bool) (l : 5*u+2<q) (t : Nat) :
    let x := (encode q).row (seed r s (!b) b)
    let k := renew r s u
    let z := edit x k false
    run x (event k) 1184=true ∧
    (detector.fires (z t) ↔ ∃m,trial r s<m ∧ m≤k ∧ t=date m ∧ b=true) ∧
    (Permit.heard z t ↔ detector.fires (z t)) ∧
    ¬finalDetector.fires (z t) ∧ ¬Stock.long z t ∧
    (z t sensor≠run x t sensor ↔ ∃m,k<m ∧ m≤done r s+q ∧ t=78+mark m ∧ b=true) := by
  have g := installed r s (done r s+q) (!b) b
  have e := @suppress r s u b
  have w : trial r s<renew r s u := by unfold renew done;omega
  have a : renew r s u<done r s+q := by unfold renew;omega
  have z := g.shortEdit e a t
  have f := g.lastEdit e a (by omega) t
  rw [actual]
  refine ⟨(g.read a).trans ?_,z.1.trans ?_,z.2.trans z.1.symm,
    fun h => ?_,fun h => ?_,(g.difference e a t).trans ?_⟩
  · rw [head,(lap _ _ _ _).1];rfl
  · apply exists_congr
    intro m
    by_cases h : m≤renew r s u
    · simp [h,show m≤done r s+q by omega,alert,and_left_comm]
    simp [h,alert]
  · exact Bool.noConfusion ((f.1.mp h).2 : false=true)
  · exact Bool.noConfusion ((f.2.mp h).2 : false=true)
  apply exists_congr
  intro m
  by_cases h : renew r s u<m
  · simp [h,show trial r s<m by omega,alert]
  simp [h]

end Rule30.TagRelay.Veto.Prefix
