import Rule30.BobbinLogicTailPrimeEpochSwitchScanFronts

/-! Any deterministic finite-state monitor reading both light fronts
has a bounded first hit. Its internal state may change on every tick.
The monitor only reads the orbit. -/

namespace Rule30.WriteChain.Scan.West

set_option maxHeartbeats 5000000

variable {n : Nat}

structure Monitor (n : Nat) where
  initial : Fin n
  next : Fin n → Picture → Fin n
  accept : Fin n → Picture → Prop

def Monitor.state (m : Monitor n) (f : Nat → Picture) : Nat → Fin n
  | 0 => m.initial
  | t+1 => m.next (m.state f t) (f t)

def Monitor.hit (m : Monitor n) (f : Nat → Picture) (t : Nat) :=
  m.accept (m.state f t) (f t)

theorem Monitor.bound (m : Monitor n) (f : Nat → Picture) {s p : Nat} (hp : 0<p)
    (h : ∀t, s≤t → f (t+p)=f t) :
    (∃t, m.hit f t) ↔ ∃t, t<s+p*n ∧ m.hit f t := by
  obtain ⟨u,v,uv,vn,same⟩ := Cascade.duplicate n
    (fun k => (m.state f (s+p*k)).val) (fun _ => Fin.isLt _)
  have period (j k : Nat) : f (s+p*k+j)=f (s+j) := by
    rw [Nat.add_right_comm]
    exact multiples h _ _ (by omega)
  have e (j : Nat) : m.state f (s+p*v+j)=m.state f (s+p*u+j) := by
    induction j with
    | zero => exact Fin.ext same.symm
    | succ j ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,state,state,ih,period,period]
  constructor
  · rintro ⟨t,a⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases l : t<s+p*n
      · exact ⟨t,l,a⟩
      have v₀ := Nat.mul_le_mul_left p vn
      have u₀ := Nat.mul_lt_mul_of_pos_left uv hp
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show s+p*v≤t by omega)
      apply ih (s+p*u+j) (by omega)
      rw [hit,e,period] at a
      rwa [hit,period]
  rintro ⟨t,_,a⟩
  exact ⟨t,a⟩

/-- A computable cutoff for every monitor size and program-dependent
but fixed depths behind the two light fronts. -/
theorem Monitor.cutoff (m : Monitor n) {x : Row} {a b : Int} {q r : Nat}
    (w : Exterior x a q) (e : East x b r) (hq : 0<q) (hr : 0<r) (k d : Nat) :
    (∃t, m.hit (fronts x a b k d) t) ↔
      ∃t, t<commonBound q r k d*n ∧ m.hit (fronts x a b k d) t := by
  obtain ⟨s,p,hp,l,f⟩ := together w e hq hr k d
  constructor
  · intro a₀
    obtain ⟨t,lt,z⟩ := (m.bound _ hp f).mp a₀
    have u := Nat.mul_le_mul_right n l
    rw [Nat.add_mul] at u
    have v := Nat.le_mul_of_pos_right s (show 0<n by have := m.initial.isLt;omega)
    exact ⟨t,by omega,z⟩
  rintro ⟨t,_,z⟩
  exact ⟨t,z⟩

end Rule30.WriteChain.Scan.West
