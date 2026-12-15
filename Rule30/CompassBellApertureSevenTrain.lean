import Rule30.CompassBellApertureSevenStone

namespace Rule30.Watched.Control.Seven.Edge

private theorem recorded (k x : Nat) (l : Motion.legal (tour k) x=true) :
    Gap (row x) (7*k) (row (Motion.result (tour k) x)) := by
  induction k generalizing x with
  | zero => exact Gap.refl _
  | succ k ih =>
    change ((!x.testBit 0) && Motion.legal (tour k) (update x))=true at l
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp l
    rw [Nat.mul_succ,Nat.add_comm]
    have h : x.testBit 0=false := by simpa using u
    exact (pulse h).trans (ih _ v)

private theorem route (k x : Nat) (l : Motion.legal (.push 15 brick :: tour k) x=true)
    (e : Motion.result (.push 15 brick :: tour k) x%2^67=stone) :
    ∃ z,z%2^67=stone ∧ Gap (row (extend x)) (7*k) (row z) := by
  rw [Motion.legal,Motion.Op.ok,Bool.true_and] at l
  rw [Motion.result] at e
  exact ⟨_,e,recorded k _ l⟩

theorem travel {x : Nat} (h : x%2^67=stone) :
    ∃ z, z%2^67=stone ∧ Gap (row (extend x)) 70 (row z) := by
  obtain ⟨a,b⟩ := Motion.sound (x:=x) (p:=⟨67,[stone]⟩) (List.mem_singleton.mpr h) checked
  exact route 10 x a (beq_iff_eq.mp b)

end Rule30.Watched.Control.Seven.Edge
