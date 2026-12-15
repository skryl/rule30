import Rule30.QuickIslandsSlots

/-! Each patch is a function of one operand, independent of
all operands before and after it. The address contains the
literal bit that reaches site zero in complemented form. -/
namespace Rule30.Quick.Islands

def board (P : Plan) := row (spread P) (seed false)

private theorem early (P Q : Plan) (i k : Nat) (h : ∀ j<i,P j=Q j) (b : k<240*slot i) :
    rail (spread P) 0 k=rail (spread Q) 0 k := by
  apply joint _ _ _ (slot i) _ _ b
  intro j _ l
  have a : cursor j<i := by
    by_cases g : cursor j<i
    · exact g
    have := grows i (cursor j) (by omega)
    have := bracket j
    omega
  rw [spread,spread,h _ a]

private theorem late (P Q : Plan) (i k : Nat) (h : ∀ j>i,P j=Q j)
    (b : width (slot i+1)≤k) : rail (spread P) 0 k=rail (spread Q) 0 k := by
  apply apart _ _ _ _ (room i) (between P i) _ k b
  intro j l
  by_cases q : j<slot (i+1)
  · rw [between P i j l q,between Q i j l q]
  have a : i<cursor j := by
    by_cases g : i<cursor j
    · exact g
    have := grows (cursor j+1) (i+1) (by omega)
    have := bracket j
    omega
  rw [spread,spread,h _ a]

theorem independent (P Q : Plan) (i k : Nat) (p : Piece i k) (v : P i=Q i) :
    rail (spread P) 0 k=rail (spread Q) 0 k := by
  let R : Plan := fun j => if j<i then P j else Q j
  have u : rail (spread P) 0 k=rail (spread R) 0 k := by
    apply early _ _ (i+1) _ _ (by have := room i;unfold Piece at p;omega)
    intro j l
    unfold R
    split
    · rfl
    rw [show j=i by omega,v]
  rw [u]
  cases i with
  | zero => have e : R=Q := by funext j;simp [R]
            rw [e]
  | succ i =>
    apply late R Q i k _ (by have := room i;unfold Piece at p;omega)
    intro j l
    exact if_neg (by omega)

theorem outside (P Q : Plan) (i k : Nat) (h : ∀ j,j≠i → P j=Q j)
    (n : ¬Piece i k) : rail (spread P) 0 k=rail (spread Q) 0 k := by
  by_cases a : k<240*slot i
  · exact early P Q i k (fun j _ => h _ (by omega)) a
  exact late P Q i k (fun j _ => h _ (by omega)) (by unfold Piece at n;omega)

theorem raw (P : Plan) (i : Nat) (a : (P i).first=false → P i=blank) :
    board P (-↑(addr i))=(P i).first := by
  let E : Plan := fun _ => blank
  have z : rail (spread E) 0=base := by
    apply empty
    intro j _
    simp [spread,E]
  rw [board,row,Decade.west]
  cases b : (P i).first
  · rw [independent P E i _ (here i) (a b),z]
    exact low i
  let R : Plan := fun j => if j=i then P i else blank
  have f : rail (spread R) 0 (addr i)≠rail (spread E) 0 (addr i) := by
    have c (j : Nat) (_ : 0≤j) (l : j<0+slot i) : spread R j=spread E j := by
      have e : cursor j≠i := by
        intro eq
        have w := (bracket j).1
        rw [eq] at w
        omega
      simp [spread,R,E,e]
    have d : (spread R (0+slot i)).first=true := by rw [Nat.zero_add,live];simpa [R] using b
    have e : (spread E (0+slot i)).first=false := by rw [Nat.zero_add,live];rfl
    exact (on_line _ _ _ _ c d e).2
  rw [z,show base (addr i)=false from low i] at f
  rw [independent P R i _ (here i) (by simp [R])]
  cases e : rail (spread R) 0 (addr i)
  · exact False.elim (f e)
  · rfl

theorem reaches (P : Plan) (i : Nat) :
    run (board P) (addr i) 0=(!(P i).first) := by
  rw [board,addr,arrival (placed _ _),live]

theorem tails (P : Plan) (n : Nat) (h : ∀ j>n,P j=blank) :
    (∀ k≥width (slot n+1),board P (-↑k)=base k) ∧
    (∀ k : Nat,10≤k → board P (1+↑k)=false) := by
  constructor
  · intro k l
    rw [board,row,Decade.west]
    exact far _ _ (after_last _ n h) _ l
  intro k l
  rw [board,row,Decade.east,sample]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (by decide : (if false=true then 0x9e8 else 0x2a8)<2^10)
    (Nat.pow_le_pow_right (by decide) l)

end Rule30.Quick.Islands
