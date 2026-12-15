import Rule30.QuickIslandsBit

/-! Fixed addresses for independent instruction patches. The
residue puts a zero of the wall at the first payload cell. -/
namespace Rule30.Quick.Islands

def slot : Nat → Nat
  | 0 => 0
  | 1 => 25
  | n+2 => 20*slot (n+1)+97

theorem room (i : Nat) : width (slot i+1)+2*(240*(slot i+1))≤240*slot (i+1) := by
  cases i with
  | zero => decide
  | succ n => rw [width,slot];omega

theorem greater (i : Nat) : slot i<slot (i+1) := by
  have a := room i
  unfold width at a
  omega

theorem grows (i j : Nat) (l : i≤j) : slot i≤slot j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (greater _))

private theorem residue (i : Nat) : ∃ m,slot (i+1)=25+143*m := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨m,e⟩ := ih
    refine ⟨4+20*m,?_⟩
    rw [slot,e]
    omega

private theorem back (k t i : Nat) :
    Lifetime.field (t+7*k) (i+143*k+16)=Lifetime.field t (i+16) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc i,Lifetime.skew,ih]

private theorem wall : base 6011=false := by
  have a : Lifetime.ground 296 6011=Lifetime.ground 9 148 :=
    congrArg Prod.fst (back 41 9 132)
  have b (i : Nat) : base i=Lifetime.ground 296 i := rfl
  rw [b,a]
  decide +kernel

theorem low (i : Nat) : base (240*slot i+11)=false := by
  cases i with
  | zero => decide +kernel
  | succ i =>
    obtain ⟨m,e⟩ := residue i
    rw [e]
    rw [show 240*(25+143*m)+11=5995+2145*(16*m)+16 by omega]
    change Lifetime.background (5995+2145*(16*m))=false
    rw [←Lifetime.background_mod,show (5995+2145*(16*m))%2145=5995%2145 by omega,
        Lifetime.background_mod]
    exact wall

def cursor : Nat → Nat
  | 0 => 0
  | j+1 => if slot (cursor j+1)≤j+1 then cursor j+1 else cursor j

theorem bracket (j : Nat) : slot (cursor j)≤j ∧ j<slot (cursor j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [cursor]
    split
    · have := greater (cursor j+1)
      omega
    · omega

theorem locate {i j : Nat} (l : slot i≤j) (u : j<slot (i+1)) : cursor j=i := by
  have a := bracket j
  by_cases x : cursor j<i
  · have := grows (cursor j+1) i (by omega)
    omega
  by_cases y : i<cursor j
  · have := grows (i+1) (cursor j) (by omega)
    omega
  omega

def spread (P : Plan) : Plan := fun j =>
  if slot (cursor j)=j then P (cursor j) else blank

theorem live (P : Plan) (i : Nat) : spread P (slot i)=P i := by
  rw [spread,locate (Nat.le_refl _) (greater i),if_pos rfl]

theorem between (P : Plan) (i j : Nat) (a : slot i<j) (b : j<slot (i+1)) :
    spread P j=blank := by
  rw [spread,locate (Nat.le_of_lt a) b,if_neg (by omega)]

theorem after (P : Plan) (n : Nat) (h : ∀ i≥n,P i=blank) (j : Nat) (a : slot n≤j) :
    spread P j=blank := by
  rw [spread]
  split
  · apply h
    by_cases e : cursor j<n
    · have := grows (cursor j+1) n (by omega)
      have := bracket j
      omega
    omega
  · rfl

theorem after_last (P : Plan) (n : Nat) (h : ∀ i>n,P i=blank)
    (j : Nat) (a : slot n<j) : spread P j=blank := by
  by_cases b : j<slot (n+1)
  · exact between _ _ _ a b
  exact after _ (n+1) h _ (by omega)

def addr (i : Nat) := 240*slot i+11
def Piece (i k : Nat) := 240*slot i≤k ∧ k<width (slot i+1)

theorem here (i : Nat) : Piece i (addr i) := by
  unfold Piece addr width
  omega

end Rule30.Quick.Islands
