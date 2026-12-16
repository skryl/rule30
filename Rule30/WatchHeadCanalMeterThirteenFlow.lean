import Rule30.WatchHeadCanalMeterThirteenCheck

/-! Every permitted low contact guarantees twelve intervening quiet ticks
and another permitted contact. This is independent of the entire suffix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
open Packet Plan.Packed

variable {x : Row} {d : Nat}

theorem finish (h : d=0 ∨ d=1) (a : Lower x 0 11)
    (q : (sector d (13+d)).holds x 0) : Admitted x := by
  obtain ⟨i,e,r⟩ := q
  obtain ⟨l,g⟩ := landed d h
  refine ⟨a,?_⟩
  rcases g i e with y|y
  · exact .inl ((r 0 (by omega)).symm.trans y)
  refine .inr ⟨_%2^5,y,?_⟩
  intro k v
  rw [Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and]
  exact r k (by omega)

theorem Admitted.low (a : Admitted x) (q : x 1=false) : (sector 0 0).holds x 0 := by
  rcases a.2 with u|⟨z,e,r⟩
  · simp [q] at u
  have p : ∀v∈[14,22,30],∀b : Bool,
      (sector 0 0).val (v+32*b.toNat)=join 1 5 v b.toNat := by decide +kernel
  have s : Has x (1+↑(5:Nat)) 1 (x 6).toNat := by
    intro i l
    rw [show i=0 by omega]
    change (x 6).toNat.testBit 0=x 6
    cases x 6 <;> rfl
  refine ⟨_,prime z e (x 6),?_⟩
  rw [p _ e]
  exact r.append s

theorem Admitted.next (a : Admitted x) (q : x 1=false) :
    trace x 0 11 13 ∧ Admitted (run x 13) := by
  have nav (i : Nat) (l : i≤13) :
      Lower (run x i) 0 (11+i) ∧ (sector 0 i).holds (run x i) 0 := by
    induction i with
    | zero => exact ⟨a.1,a.low q⟩
    | succ i ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      exact (Stage.advance u v (safeLap ⟨i,l⟩)).2
  have h := nav 13 (by decide)
  refine ⟨⟨?_,h.1⟩,finish (d:=0) (.inl rfl) (h.1.phase (by decide)) h.2⟩
  intro i l
  obtain ⟨u,v⟩ := nav i (by omega)
  exact ⟨u,(Stage.advance u v (safeLap ⟨i,l⟩)).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
