import Rule30.TwoResidueRun

/-!
All 6M entries are proper remainder branches, including on inputs
outside the image of the counter encoding. The five possible output
strides are 2M, 3M, 6M, 12M and 18M.
-/
namespace Rule30.Two.Residue
open Ray (Label Table State)
variable {m : Nat}

def Shape (m : Nat) (e : Line) :=
  e.b<e.a ∧ ∃ f∈([2,3,6,12,18] : List Nat), e.a=(m+1)*f

theorem scaled (q : Label m) {f b : Nat} (l : b<f) (a : f∈([2,3,6,12,18] : List Nat)) :
    Shape m (line q f b) := ⟨fit q l,f,a,rfl⟩

theorem proper (r : Nat) (b : r<6) (i : Instr (Label m)) (e : Line)
    (h : order r i=some e) : Shape m e := by
  cases i <;> simp only [order] at h
  all_goals try split at h
  all_goals cases h
  all_goals exact scaled _ (by omega) (by decide)

theorem shape (p : Table m) (i : Fin (compile p).d) (e : Line)
    (h : (compile p).rows i=some e) : Shape m e := by
  have l : i.val/(m+1)<6 := by
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_comm]
    exact i.isLt
  exact proper _ l _ _ h

theorem rank {i : Nat} (a : i<radix m) (k : Nat) :
    let z := i+radix m*k
    z%radix m=i ∧ z/radix m=k := by
  dsimp only
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
    Nat.add_mul_div_left _ _ (by unfold radix;omega),Nat.div_eq_of_lt a,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem progression (p : Table m) (i : Fin (compile p).d) (e : Line)
    (h : (compile p).rows i=some e) (k : Nat) :
    let x := i.val+radix m*k
    let y := (compile p).next x
    y=e.a*k+e.b ∧ y/e.a=k ∧ y%e.a=e.b := by
  obtain ⟨a,b⟩ := rank (m:=m) i.isLt k
  have c : (compile p).lookup (i.val+radix m*k)=some e := by
    unfold Machine.lookup
    have eq : (⟨(i.val+radix m*k)%(compile p).d,Nat.mod_lt _ (compile p).pos⟩ :
        Fin (compile p).d)=i := Fin.ext a
    rwa [eq]
  have d := (shape p i e h).1
  dsimp only
  rw [Machine.next,c]
  simp only [compile,b,Line.eval]
  refine ⟨trivial,?_⟩
  rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt d,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt d,Nat.zero_add]
  exact ⟨rfl,rfl⟩

end Rule30.Two.Residue
