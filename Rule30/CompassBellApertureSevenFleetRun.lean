import Rule30.CompassBellApertureSevenDot

namespace Rule30.Watched.Control.Seven.Edge

private theorem quietRoute (k x : Nat) (l : Motion.legal (tour k) x=true) :
    Gap (row x) (7*k) (row (Motion.result (tour k) x)) := by
  induction k generalizing x with
  | zero => exact Gap.refl _
  | succ k ih =>
    change ((!x.testBit 0) && Motion.legal (tour k) (update x))=true at l
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp l
    rw [Nat.mul_succ,Nat.add_comm]
    have h : x.testBit 0=false := by simpa using u
    exact (pulse h).trans (ih _ v)

private theorem moves (k x : Nat) (l : Motion.legal (.push 15 brick :: tour k) x=true)
    (e : Onward (Motion.result (.push 15 brick :: tour k) x)) :
    ∃ z,Onward z ∧ Gap (row (extend x)) (7*k) (row z) := by
  rw [Motion.legal,Motion.Op.ok,Bool.true_and] at l
  rw [Motion.result] at e
  exact ⟨_,e,quietRoute k _ l⟩

theorem Onward.next {x : Nat} (h : Onward x) :
    ∃ z, Onward z ∧ Gap (row (extend x)) 70 (row z) := by
  obtain ⟨a,b⟩ := Motion.sound (x:=x) (p:=⟨38,fleet⟩) h fleetCheck
  exact moves 10 x a (List.contains_iff_mem.mp b)

theorem Onward.odd {x : Nat} (h : Onward x) : x.testBit 0=true := by
  have e : fleet.all (fun u => u.testBit 0)=true := by decide +kernel
  rw [initial x 38 0 (by decide)]
  exact List.all_eq_true.mp e _ h

theorem Onward.delayed {x : Nat} (h : Onward x) (n : Nat) :
    First (row (train n x)) (70*n) := by
  induction n generalizing x with
  | zero =>
    refine ⟨(gate x).mpr h.odd,?_⟩
    intro i l;omega
  | succ n ih =>
    obtain ⟨z,v,g⟩ := h.next
    rw [Nat.mul_succ,Nat.add_comm (70*n) 70,←train_step]
    exact (transport n g).completes (ih v)

theorem journey_ok {x y k : Nat} (m : Match x y (38+7*k)) (e : journey k y=true) :
    ∃ z, Onward z ∧ Gap (row x) (7*k) (row z) := by
  induction k generalizing x y with
  | zero =>
    refine ⟨x,?_,Gap.refl _⟩
    change x%2^(38+7*0) ∈ fleet
    rw [m.clip]
    exact List.contains_iff_mem.mp e
  | succ k ih =>
    rw [journey,Bool.and_eq_true] at e
    have a : x.testBit 0=false := by rw [m 0 (by omega)];simpa using e.1
    have b : Match (update x) (update y) (38+7*k) := by
      have c : update x%2^(38+7*k)=update y%2^(38+7*k) := by
        rw [clipped,clipped y,show 38+7*k+7=38+7*(k+1) by omega,m.clip]
      exact fun i l => (Match.same c i l).trans (initial (update y) (38+7*k) i l).symm
    obtain ⟨z,h,g⟩ := ih b e.2
    rw [Nat.mul_succ,Nat.add_comm (7*k) 7]
    exact ⟨z,h,(pulse a).trans g⟩

theorem launches {x : Nat} (h : Match x (capture (dot 5) 1459) 1459) (n : Nat) :
    First (row (train n x)) (1421+70*n) := by
  obtain ⟨z,u,e⟩ := journey_ok (k:=203) h single
  exact (transport n e).completes (u.delayed n)

end Rule30.Watched.Control.Seven.Edge
