import Rule30.CanalAncestryTest

/-!
Successful admission has a finite prefix witness. The same prefix works
with every eastern continuation, including any fixed periodic background.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
open Packet
variable {p t m v : Nat}

theorem sufficient (h : allow p t m v=true) :
    ∃ z, ∀ (x : Row) (b : Int), Lower x b p → Has x (b+1) (m+t) z →
      Quiet x b t ∧ Has (run x t) (b+1) m v := by
  induction t generalizing m v with
  | zero => exact ⟨v,fun _ _ _ w => ⟨fun i r => by omega,w⟩⟩
  | succ t ih =>
    rw [allow,List.any_eq_true] at h
    obtain ⟨s,_,k⟩ := h
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at k
    obtain ⟨z,hz⟩ := ih k.2
    refine ⟨z,?_⟩
    intro x b l a
    rw [show m+(t+1)=m+1+t by omega] at a
    obtain ⟨u,d⟩ := hz x b l a
    have c := (wall l u).current
    have w : Has (run x t) b (m+2) (pull v m s) := by
      intro i hi
      cases i with
      | zero => rw [Int.natCast_zero,Int.add_zero,c,k.1.1]
      | succ i =>
        have y := d i (by omega)
        rw [Nat.testBit_shiftRight,show 1+i=i+1 by omega] at y
        rw [y]
        congr 1
        omega
    refine ⟨?_,(realize w).1⟩
    intro i hi
    by_cases e : i<t
    · exact u i e
    rw [show i=t by omega,hit,c]
    rintro ⟨r,f⟩
    rcases k.1.2 with g|g
    · exact Bool.false_ne_true (r.symm.trans g)
    rw [w 1 (by omega),Int.natCast_one,f] at g
    contradiction

theorem exactTest (p t m v : Nat) (b : Int) :
    allow p t m v=true ↔
    ∃ x, Lower x b p ∧ Quiet x b t ∧ Has (run x t) (b+1) m v := by
  constructor
  · intro h
    obtain ⟨z,f⟩ := sufficient h
    exact ⟨lay b p z,lower _ _ _,f _ _ (lower _ _ _) (fun _ _ => (upper _ _ _ _).symm)⟩
  rintro ⟨_,l,q,w⟩
  exact necessary l q w

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
