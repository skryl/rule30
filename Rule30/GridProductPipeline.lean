import Rule30.GridProductEnable

/-!
Restrict to a single uninterrupted chain, starting at the Peres
result. Even predicting the enable bits of every second instruction
well after a common cut needs arbitrarily many distinct summaries.
-/
namespace Rule30.Grid.Product.Memory
open Wire (Digits)
open Wire.Peres (Data)
variable {σ : Type}

def width (D : Nat) := 3*D+2
def first (m D h : Nat) :=
  let v := waitFor m 2 (width D) h
  2*D+3+2*((v+2)/3)

def skip (m D h : Nat) :=
  let v := waitFor m 2 (width D) h
  3*((v+2)/3)-v

theorem align (m D h i : Nat) :
    let L := width D
    skip m D h≤2 ∧ cut L+1=6*D+8 ∧
      whenAt (cut L) (waitFor m 2 L h+(skip m D h+3*i))=
        3*(first m D h+2*i) := by
  unfold skip first whenAt cut width
  dsimp only
  omega

/-- Each tested gate belongs to the very same chain. Its keep bit
is exactly the local sensitivity of one result to the previous one. -/
theorem chain (m : Nat) (p : Data) (k j : Nat) (x y : Digits) :
    let w := join k x y
    let a := state m p w j
    let b := state m p w (j+1)
    let op := operation m p k (3*j) x y
    b=applyOp op a ∧
      run (change (rowAt m p w j)) 3 1=(b ^^ op.keep) := by
  dsimp only
  rw [exact_op]
  exact ⟨performs _ _ _ _,feedback _ _ _ _⟩

/-- The common prefix contains exactly 6D+8 literals after the Peres
packet. The tested operations are numbered first, first+2, ..., first+2D.
The start can be arbitrarily late and never depends on the data. -/
theorem pipeline {m D h : Nat} {p : Data} (l : start m 2 (width D)≤2^h)
    (store : Digits → σ) (decode : σ → Nat → Digits → Bool)
    (pool : List σ) (cover : ∀ x,store x∈pool)
    (ok : ∀ i≤D, Predicts m p (cut (width D)) (3*(first m D h+2*i)) store decode) :
    D+1≤pool.length := by
  apply sparse (n:=D) (p:=p) l (fun i => skip m D h+3*i) _ _
    store (compareAt (cut (width D)) decode) pool cover
  · intro i e
    apply recovers
    rw [(align m D h i).2.2]
    exact ok i e
  · intro i e
    have := (align m D h i).1
    unfold width
    dsimp only
    omega
  · intro j i e
    dsimp only
    omega

theorem unlimited (m : Nat) (p : Data) (pool : List σ)
    (store : Nat → Digits → σ) (decode : Nat → σ → Nat → Digits → Bool)
    (cover : ∀ k x,store k x∈pool) :
    ¬∀ k j, k<3*j → Predicts m p k (3*j) (store k) (decode k) := by
  intro ok
  let D := pool.length
  let h := start m 2 (width D)
  have l : start m 2 (width D)<2^h := Nat.lt_two_pow_self
  have g := pipeline (p:=p) (Nat.le_of_lt l) (store (cut (width D)))
    (decode (cut (width D))) pool (cover _) (fun i _ => ok _ _ (by
      unfold cut width first
      dsimp only
      omega))
  exact Nat.not_succ_le_self _ g

end Rule30.Grid.Product.Memory
