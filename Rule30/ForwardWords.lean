import Rule30.ForwardPhysical

/-!
Prescribe an arbitrary finite list of bits to be written at the
successive second-port gates. Every written bit remains readable in
parallel with the others, as the array continues to grow.
-/
namespace Rule30.Twin.Dual.Bank.Gate

def choose (s : Pair) (v : Bool) := v == (s.a || s.b)

def compileBits : Pair → List Bool → List Bool
  | _,[] => []
  | s,v::vs => choose s v :: compileBits ⟨v,v ^^ s.b⟩ vs

theorem chosen (s : Pair) (v : Bool) : result s (choose s v)=⟨v,v ^^ s.b⟩ := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> cases v <;> rfl

theorem skip (s : Pair) (c : Bool) (p : List Bool) (n : Nat) :
    stateAt s (c::p) (n+1)=stateAt (result s c) p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stateAt,ih,stateAt,choice,choice]
    rfl

theorem length (s : Pair) (vs : List Bool) : (compileBits s vs).length=vs.length := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih => rw [compileBits,List.length_cons,List.length_cons,ih]

theorem output_bit (s : Pair) (vs : List Bool) {i : Nat} (a : i<vs.length) :
    (stateAt s (compileBits s vs) (i+1)).a=vs[i] := by
  induction vs generalizing i s with
  | nil => simp at a
  | cons v vs ih =>
    rw [compileBits,skip,chosen]
    cases i with
    | zero => rfl
    | succ i => exact ih _ (by simpa using a)

theorem arbitrary (w : Wall) (s : Pair) (vs : List Bool) :
    ∃ p : List Bool,p.length=vs.length ∧
      ∀ (i m : Nat) (a : i<vs.length), i≤m →
        point w s p m 2 (base 0 i+32)=vs[i] ∧
        point w s p m 6 (base 0 i+82)=vs[i] ∧
        point w s p (m+1) 0 (base 0 (i+1)+12)=vs[i] := by
  refine ⟨compileBits s vs,length _ _,?_⟩
  intro i m a b
  rw [observed,observed,observed,← output_bit s _ a]
  obtain ⟨_,_,h,_,u,_⟩ := operates s (compileBits s vs) b
  have q := (operates s (compileBits s vs) (Nat.succ_le_succ b)).1
  have a₁ := congrArg Pair.a u
  have a₂ := congrArg Pair.a q
  rw [show base 0 i+82=base 0 i+70+12 by omega]
  dsimp only [ports] at a₁ a₂
  exact ⟨h,a₁,a₂⟩

end Rule30.Twin.Dual.Bank.Gate
