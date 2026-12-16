import Rule30.WatchHeadCanalMeterThirteenFlow

/-! A receiver at the right phase self-synchronizes even if the entire
east was initially unspecified, provided there was no earlier arrival. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
open Packet Plan.Packed

variable {x : Row} {s : Stage} {t : Nat}

private theorem initial (x : Row) : (sector 1 0).holds x 0 := by
  let f (i : Nat) := x (1+↑i)
  have p : Has x 1 6 (Plan.Packed.pack f 6) := by
    intro i l
    simp [Plan.Packed.pack_bit,l,f]
  have q : ∀v : Fin 64,v.val∈(sector 1 0).free ∧ (sector 1 0).val v.val=v.val := by
    decide +kernel
  obtain ⟨j,e⟩ := q ⟨_,Plan.Packed.pack_lt f 6⟩
  refine ⟨_,j,?_⟩
  rw [e]
  exact p

private theorem pruned (a : Lower x 0 t) (q : s.holds x 0) (d : ¬hit x 0) :
    (prune s t).holds x 0 := by
  obtain ⟨i,e,r⟩ := q
  refine ⟨i,List.mem_filter.mpr ⟨e,?_⟩,r⟩
  rw [Bool.or_eq_true,Bool.not_eq_true']
  have p : (s.val i).testBit 0=x 1 := r 0 (by simp [Stage.width])
  rw [p,←a.current]
  cases h : x 0
  · exact .inr (Bool.eq_false_iff.mpr (fun u => d ⟨h,u⟩))
  exact .inl rfl

theorem synchronize (a : Lower x 0 10) (d : ∀i<14,¬hit (run x i) 0) :
    Admitted (run x 14) := by
  have nav (i : Nat) (l : i≤14) :
      Lower (run x i) 0 (10+i) ∧ (sector 1 i).holds (run x i) 0 := by
    induction i with
    | zero => exact ⟨a,initial x⟩
    | succ i ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      exact (Stage.advance u (pruned u v (d i l)) (warm ⟨i,l⟩)).2
  have h := nav 14 (by decide)
  exact finish (d:=1) (.inr rfl) (h.1.phase (by decide)) h.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
