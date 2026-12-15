import Rule30.QuickIslandsGroveReverse

/-! Every trial receives two independent input bits. The two
writes act on the same running parity. -/
namespace Rule30.Quick.Islands.Grove

abbrev Pairs := List (Bool × Bool)

def pair (x : Pairs) (i : Nat) := x[i]?.getD (false,false)

def digit (b : Bool) : Letter := if b then .toggle else .idle

def data : Pairs → Data
  | [] => []
  | (a,b)::xs => digit a::digit b::.test::data xs

def oddSoFar (x : Pairs) : Nat → Bool
  | 0 => false
  | i+1 => (oddSoFar x i ^^ (pair x i).1) ^^ (pair x i).2

theorem length_data (x : Pairs) : (data x).length=3*x.length := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    cases p
    simp only [data,List.length_cons,ih]
    omega

theorem data_cells {x : Pairs} {i : Nat} (l : i<x.length) :
    cell (data x) (3*i)=digit (pair x i).1 ∧
    cell (data x) (3*i+1)=digit (pair x i).2 ∧
    cell (data x) (3*i+2)=.test := by
  induction x generalizing i with
  | nil => simp at l
  | cons p x ih =>
    cases p
    cases i with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ i =>
      have g := ih (i:=i) (by simpa using l)
      rw [show 3*(i+1)=3*i+3 by omega,show 3*i+3+1=3*i+1+3 by omega,
        show 3*i+3+2=3*i+2+3 by omega]
      simpa [cell,pair,data] using g

private theorem classify {x : Pairs} {j : Nat}
    (l : j<(data x).length) (e : cell (data x) j=.test) :
    ∃ i<x.length,j=3*i+2 := by
  rw [length_data] at l
  have g : j/3<x.length := by omega
  have c := data_cells g
  refine ⟨_,g,?_⟩
  have q (b : Bool) : digit b≠.test := by cases b <;> decide
  have z : j≠3*(j/3) := fun a => q _ (c.1.symm.trans ((congrArg _ a.symm).trans e))
  have y : j≠3*(j/3)+1 := fun a => q _ (c.2.1.symm.trans ((congrArg _ a.symm).trans e))
  omega

private theorem sizes {x : Pairs} {i : Nat} (l : i<x.length) :
    distance (data x) (3*i+2)=distance (data x) (3*i)+
      (out (digit (pair x i).1)).length+(out (digit (pair x i).2)).length ∧
    distance (data x) (3*(i+1))=distance (data x) (3*i+2)+10 := by
  have m := length_data x
  obtain ⟨a,b,c⟩ := data_cells l
  constructor
  · rw [next_length (i:=3*i+1) (by omega),next_length (i:=3*i) (by omega),a,b]
  rw [show 3*(i+1)=3*i+2+1 by omega,advance (by omega) c]

private theorem shift_bits (k : Nat) (m : k%5=0) (p a b : Bool) (e : k%10=5 ↔ p=true) :
    (k+(out (digit a)).length+(out (digit b)).length)%10=5 ↔ ((p ^^ a) ^^ b)=true := by
  cases p <;> cases a <;> cases b <;> simp [digit,out,U] at e ⊢ <;> omega

theorem running (x : Pairs) (i : Nat) (l : i≤x.length) :
    distance (data x) (3*i)%10=5 ↔ oddSoFar x i=true := by
  induction i with
  | zero => change 0=5 ↔ false=true; decide
  | succ i ih =>
    rw [(sizes l).2,(sizes l).1,oddSoFar,Nat.add_mod_right]
    exact shift_bits _ (residue _ _) _ _ _ (ih (by omega))

theorem parity {x : Pairs} {i : Nat} (l : i<x.length) :
    distance (data x) (3*i+2)%10=5 ↔ oddSoFar x (i+1)=true := by
  have h := running x (i+1) l
  rwa [(sizes l).2,Nat.add_mod_right] at h

theorem paired (x : Pairs) (j : Nat) :
    hit (data x) j ↔ ∃ i<x.length,j=3*i+2 ∧ oddSoFar x (i+1)=true := by
  constructor
  · rintro ⟨l,e,h⟩
    obtain ⟨i,g,rfl⟩ := classify l e
    exact ⟨i,g,rfl,(parity g).mp h⟩
  rintro ⟨i,l,rfl,e⟩
  exact ⟨by rw [length_data];omega,(data_cells l).2.2,(parity l).mpr e⟩

theorem paired_miss (x : Pairs) (j : Nat) :
    miss (data x) j ↔ ∃ i<x.length,j=3*i+2 ∧ oddSoFar x (i+1)=false := by
  constructor
  · rintro ⟨l,e,h⟩
    obtain ⟨i,g,rfl⟩ := classify l e
    exact ⟨i,g,rfl,Bool.eq_false_iff.mpr (fun q => by have := (parity g).mpr q;omega)⟩
  rintro ⟨i,l,rfl,e⟩
  have a := parity l
  rw [e] at a
  have := residue (data x) (3*i+2)
  exact ⟨by rw [length_data];omega,(data_cells l).2.2,by simp at a;omega⟩

end Rule30.Quick.Islands.Grove
