import Rule30.RingReleaseGate

/-! No initial cell may contain a precomputed two-input function.
Each belongs to a constant, an x field, a y field or a z field. Its expression
can be computed without knowing either input value. -/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1200000

def X (d i : Nat) := i=0 ∨ i=4+6*d
def Y (d i : Nat) := i=3+3*d ∨ i=7+9*d
def Z (d i : Nat) := i=11+12*d
def load (d : Nat) (z : Inputs) := steps (tape (packet d z)) d

theorem basePins (d i : Nat) (z z' : Inputs)
    (hx : X d i → z.x=z'.x) (hy : Y d i → z.y=z'.y) :
    tape (base d z) i=tape (base d z') i := by
  have e (a b : Word) (i : Nat) :
      tape (a++b) i=if i<a.length then tape a i else tape b (i-a.length) := by
    unfold tape
    split
    · rw [List.getElem?_append_left (by omega)]
    rw [List.getElem?_append_right (by omega)]
  have s : (space d).length=3*d := List.length_replicate
  unfold X Y at *
  simp only [base,e,List.length_append,List.length_cons,List.length_nil,s]
  split
  · split
    · split
      · split
        · split
          · split
            · rw [hx (by omega)]
            rfl
          by_cases h : i-(0+1+3*d)=2
          · rw [hy (by omega)]
          rcases (show i-(0+1+3*d)=0 ∨ i-(0+1+3*d)=1 by omega) with l|l <;> rw [l] <;> rfl
        rfl
      rw [hx (by omega)]
    rfl
  let j := i-(1+3*d+3+3*d+1+3*d)
  change tape [true,true,z.y,false] j=tape [true,true,z'.y,false] j
  by_cases h : j=2
  · rw [hy (by unfold j at *;omega)]
  match j with
  | 0 | 1 => rfl
  | 2 => contradiction
  | _+3 => rfl

theorem pins (d i : Nat) (z z' : Inputs)
    (hx : X d i → z.x=z'.x) (hy : Y d i → z.y=z'.y) (hz : Z d i → z.z=z'.z) :
    tape (packet d z) i=tape (packet d z') i := by
  have e (a b : Word) (i : Nat) :
      tape (a++b) i=if i<a.length then tape a i else tape b (i-a.length) := by
    unfold tape
    split
    · rw [List.getElem?_append_left (by omega)]
    rw [List.getElem?_append_right (by omega)]
  have h (u : Inputs) : (base d u).length=9+9*d := by simp [base,space];omega
  have a : (space d).length=3*d := List.length_replicate
  simp only [packet,e,List.length_append,h,a]
  split
  · split
    · exact basePins _ _ _ _ hx hy
    rfl
  let j := i-(9+9*d+3*d)
  change tape [true,true,!z.z] j=tape [true,true,!z'.z] j
  by_cases l : j=2
  · rw [hz (by unfold j at l;unfold Z;omega)]
  match j with
  | 0 | 1 => rfl
  | 2 => contradiction
  | _+3 => rfl

def One (a : Inputs → Bool) := a=Inputs.x ∨ a=Inputs.y ∨ a=Inputs.z

theorem literal (d i : Nat) : ∃ a, One a ∧
    ∀ z z' : Inputs,a z=a z' → load d z i=load d z' i := by
  by_cases r : ∃m,X d m ∧ m≤i ∧ i≤m+2*d
  · obtain ⟨m,h,u,v⟩ := r
    refine ⟨_,.inl rfl,fun z z' e => ?_⟩
    apply local_steps
    intro j l k
    exact pins d j z z' (fun _ => e) (fun t => by unfold X at h;unfold Y at t;omega)
      (fun t => by unfold X at h;unfold Z at t;omega)
  by_cases q : ∃m,Y d m ∧ m≤i ∧ i≤m+2*d
  · obtain ⟨m,h,u,v⟩ := q
    refine ⟨_,.inr (.inl rfl),fun z z' e => ?_⟩
    apply local_steps
    intro j l k
    exact pins d j z z' (fun t => False.elim (r ⟨_,t,l,k⟩)) (fun _ => e)
      (fun t => by unfold Y at h;unfold Z at t;omega)
  refine ⟨_,.inr (.inr rfl),fun z z' e => ?_⟩
  apply local_steps
  intro j l k
  exact pins d j z z' (fun t => False.elim (r ⟨_,t,l,k⟩))
    (fun t => False.elim (q ⟨_,t,l,k⟩)) (fun _ => e)

end Rule30.RingRelease
