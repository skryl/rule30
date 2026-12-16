import Rule30.PentaMirrorLane

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}

theorem travel (z : Lane) (x : Bool) (j : Nat) :
    (tick z x).mark j=true ↔
      ∃i,z.mark i=true ∧ j=if z.color i=.go then i+1 else i := by
  rw [tick,Bool.or_eq_true]
  constructor
  · rintro (h|h)
    · rw [stay,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨j,h.1,by rw [if_neg h.2]⟩
    cases j with
    | zero => contradiction
    | succ j =>
      rw [move,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨j,h.1,by rw [if_pos h.2]⟩
  rintro ⟨i,h,rfl⟩
  split
  · rename_i g
    exact Or.inr (by rw [move,h,g];rfl)
  rename_i g
  exact Or.inl (by simp [stay,h,g])

theorem marked (D N : Nat) (b : Bits) (t i : Nat) :
    (lane D N b t).mark i=true ↔ i=wall D N t := by
  induction t generalizing i with
  | zero => simp [lane,initial,wall]
  | succ t ih =>
    rw [lane,travel,wall]
    simp only [ih,exists_eq_left,shift]


theorem east (D N : Nat) (b : Bits) (i t : Nat) (l : i≤t) :
    ray (lane D N b t) (b t) i=b (t-i) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [show t+1-(i+1)=t-i by omega]
      exact ih t (by omega)

theorem previous (D N : Nat) (b : Bits) (i t : Nat) (l : i<t) :
    (lane D N b t).last i=b (t-i-1) := by
  cases t with
  | zero => omega
  | succ t =>
    change ray (lane D N b t) (b t) i=_
    rw [east D N b i t (by omega)]
    congr 1
    omega

theorem emits (g : Good D N) (b : Bits) (k : Nat) :
    let a := date D N k
    let i := place D N k
    let z := lane D N b a
    pick (flash k) (ray z (b a) i) (z.last i)=b (send k) := by
  have := (coords g k).2.1
  unfold early send at this
  dsimp only
  rw [east _ _ _ _ _ (by omega),previous _ _ _ _ _ (by omega),flash]
  split <;> rw [pick] <;> congr 1 <;> unfold send <;> omega


end Rule30.Penta.Mirror
