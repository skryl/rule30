import Rule30.WatchHeadCanalCadenceSource

/-! Every negative input with at least one ring continues writing
forever. The first turn on which a positive input marks depends
on its first two bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence

variable (k : Nat) (a b c : Bool)

theorem repeating (n : Nat) :
    Span (visit (lap (k+1))) (7*n) (visit (lap (k+1))) n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := rotates (lap k)
    rw [lastRing] at h
    rw [Nat.mul_succ]
    exact join ih h

theorem loop (i : Nat) :
    ¬CTS.halted (iterateSource CTS.next (visit (lap (k+1))) i) ∧
    ¬goal.marked (iterateSource CTS.next (visit (lap (k+1))) i) :=
  passing (repeating k (i+1)).2.1 (by omega)

theorem recurrence :
    Span (source k false b false) (size k) (visit (lap (k+b.toNat))) (k+b.toNat) := by
  have q := generation k false b false
  cases b
  · simpa [feed] using q
  simpa [feed,lap,Nat.add_comm 1] using q

theorem endless (h : 0<k+b.toNat) (i : Nat) :
    ¬CTS.halted (iterateSource CTS.next (source k false b false) i) ∧
    ¬goal.marked (iterateSource CTS.next (source k false b false) i) := by
  by_cases e : i<size k
  · exact earlier k false b false (by unfold turn;omega)
  rw [show i=size k+(i-size k) by omega,Latch.Scan.add,(recurrence k b).1,
    show k+b.toNat=(k+b.toNat-1)+1 by omega]
  exact loop ..

theorem never : ¬marked k false b false := by
  rintro ⟨i,q⟩
  by_cases e : i<size k
  · exact (earlier k false b false (i:=i) (by unfold turn;omega)).2 q
  rw [show i=size k+(i-size k) by omega,Latch.Scan.add,(recurrence k b).1] at q
  cases u : k+b.toNat with
  | zero => rw [u] at q;exact Queue.silent (p:=goal) (show CTS.halted (visit (lap 0)) from rfl) _ q
  | succ r => rw [u] at q;exact (loop _ _).2 q

theorem sourceVerdict : marked k a b c ↔ yes a c := by
  refine ⟨?_,fun q => ⟨_,now k a b c q⟩⟩
  intro h
  cases a
  · cases c
    · exact False.elim (never k b h)
    exact .inr rfl
  exact .inl rfl

theorem activeForever (n : Nat) :
    Span (source (k+1) false b false) (size (k+1)+7*n)
      (visit (lap (k+1+b.toNat))) (k+1+b.toNat+n) := by
  have h := repeating (k+b.toNat) n
  rw [show k+b.toNat+1=k+1+b.toNat by omega] at h
  exact join (recurrence (k+1) b) h

theorem later :
    turn k false true=size k+7 ∧ turn k true b=size k ∧ turn k false false=size k :=
  ⟨rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
