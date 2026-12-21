import Rule30.GridRevisitMajorityTrailSparsePairInput

/-!
The same two-cell stream computes both parity and a running OR. A continuously blank continuation of the operands keeps the OR high at every later contact after the first high input.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

def literals (f : Data) : Program := fun i=>(f i,false)

def any (f : Data) : Nat → Bool
  | 0 => f 0
  | n+1 => any f n || f (n+1)

theorem any_iff (f : Data) (k : Nat) :
    any f k=true ↔ ∃j,j≤k ∧ f j=true := by
  induction k with
  | zero => simp [any]
  | succ k ih =>
    rw [any,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,g,p⟩ | g)
      · exact ⟨j,by omega,p⟩
      exact ⟨_,Nat.le_refl _,g⟩
    rintro ⟨j,g,p⟩
    by_cases e : j=k+1
    · exact Or.inr (by rwa [←e])
    exact Or.inl ⟨j,by omega,p⟩

def active (d : Digit) := d.1 || d.2

theorem or_gate (a : Bool) (r : Digit) :
    active (combine (a,false) r)=(a || active r) := by
  rcases r with ⟨b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem operation (f : Data) (k : Nat) (a : Digit) :
    (past (literals f) (k+1) a).1=(parity f k ^^ a.1) ∧
    active (past (literals f) (k+1) a)=(any f k || active a) := by
  induction k generalizing a with
  | zero =>
    rw [past,past]
    exact ⟨rfl,or_gate _ _⟩
  | succ k ih =>
    rw [past,parity,any]
    obtain ⟨b,c⟩ := ih (combine (literals f (k+1)) a)
    rw [b,c,show literals f (k+1)=(f (k+1),false) from rfl,or_gate,
      Bool.or_assoc,Bool.xor_assoc]
    exact ⟨rfl,rfl⟩

theorem scan (f : Data) (k : Nat) :
    (value (literals f) k).1=parity f k ∧ active (value (literals f) k)=any f k := by
  cases k with
  | zero => simp [value,past,active,literals,parity,any]
  | succ k =>
    obtain ⟨a,b⟩:=operation f k (literals f (k+1))
    rw [value,a,b,any,parity]
    simp [active,literals]

theorem both (f : Data) (w k : Nat) (s : Row) :
    let r:=sample (frame (source w (literals f) s) (tick w k)) 0
    r.1=parity f k ∧ (active r=true ↔ ∃i,i≤k ∧ f i=true) := by
  dsimp only
  rw [(execute _ _ _ _).1,(scan _ _).1,(scan _ _).2,any_iff]
  exact ⟨rfl,Iff.rfl⟩

end Rule30.Grid.Revisit.Majority.Trail.Sparse
