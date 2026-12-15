import Rule30.TwoRayBoundary

/-!
One fixed three-instruction machine. For each moving right strip there
are two inputs on which the *whole infinite observed histories* agree
and exactly one source run halts. This targets this particular encoding
and those strips only. The stationary detector problem remains open.
-/
namespace Rule30.Two.Ray.Boundary
open Arithmetic Ruler Stored
open Transit.Post (marker ray rays)

def parity : Table 2 := fun q =>
  if q.val=0 then .decX 1 2 else if q.val=1 then .decX 0 1 else .halt

def initial (x : Nat) : State 2 := ⟨0,x,0⟩

def accepts (c : State 2) := Halts (step parity) (stopped parity) c

theorem moves (c : State 2) (a : ¬stopped parity c) :
    accepts c ↔ accepts (step parity c) := by
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact False.elim (a h)
    | succ n => exact ⟨n,h⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,h⟩

theorem pair (x : Nat) : accepts (initial (x+2)) ↔ accepts (initial x) := by
  rw [moves _ (by simp [stopped,parity,initial])]
  change accepts ⟨1,x+1,0⟩ ↔ _
  rw [moves _ (by simp [stopped,parity])]
  rfl

theorem even (n : Nat) : accepts (initial (2*n)) := by
  induction n with
  | zero => exact ⟨1,rfl⟩
  | succ n h => rwa [Nat.mul_succ,pair]

theorem odd (n : Nat) : ¬ accepts (initial (2*n+1)) := by
  induction n with
  | zero =>
    rw [moves _ (by simp [stopped,parity,initial])]
    have f (k : Nat) : iterateSource (step parity) ⟨1,0,0⟩ k=⟨1,0,0⟩ := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    change ¬accepts ⟨1,0,0⟩
    rintro ⟨k,h⟩
    rw [f] at h
    exact (by simp [stopped,parity,initial] : ¬stopped parity ⟨1,0,0⟩) h
  | succ n h =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega,pair]
    exact h

def cutoff (n : Nat) := 34+4*n

def record (x : Nat) := insert parity (code parity (initial x))

theorem common (n : Nat) : Agree (cutoff n) (record (2*n+1)) (record (2*n+2)) := by
  intro j h
  have r : ROM.length 2=24 := rfl
  simp only [record,Stored.insert,r]
  split
  · rename_i a
    have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [code,pack,initial,unary]
  split
  · rfl
  rename_i _ b
  obtain ⟨k,e⟩ : ∃ k, j-24=k+7 := ⟨j-31,by omega⟩
  rw [e,code,code,pack,pack]
  simp only [initial,unary]
  unfold cutoff at h
  by_cases d : k≤2
  · rw [if_pos d,if_pos d]
  rw [decide_eq_true (by omega : (k-(2+1))/2+1<2*n+1),
    decide_eq_true (by omega : (k-(2+1))/2+1<2*n+2)]

theorem different (n : Nat) :
    record (2*n+1) (cutoff n)≠record (2*n+2) (cutoff n) := by
  have r : ROM.length 2=24 := rfl
  unfold record cutoff
  rw [Stored.insert,Stored.insert,r,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show 34+4*n-24=(3+4*n)+7 by omega,code,code,pack,pack,if_neg (by omega : ¬3+4*n≤2),if_neg (by omega : ¬3+4*n≤2)]
  simp only [initial,unary,if_pos (by omega : (3+4*n-(2+1))%2=0)]
  simp only [decide_eq_true (by omega : (3+4*n-(2+1))/2+1<2*n+2),
    decide_eq_false (by omega : ¬ (3+4*n-(2+1))/2+1<2*n+1)]
  decide

def row (x : Nat) := encoder.row (input parity (initial x))

theorem boundary (n t : Nat) :
    Rightmost (frame (row (2*n+1)) t) (frame (row (2*n+2)) t) (ray (cutoff n)) := by
  rw [row,row,prepare,prepare]
  have read (x j : Nat) (l : 2*n+1≤x) (b : j≤cutoff n) :
      raw (bank (Stored.boot parity (initial x))) j=record x j := by
    apply Stored.init
    simp only [room,size,initial,show ROM.length 2=24 by rfl]
    unfold cutoff at b
    omega
  apply frontier
  · intro j l
    rw [read _ _ (by omega) (by omega),read _ _ (by omega) (by omega)]
    exact common n _ l
  rw [read _ _ (by omega) (by omega),read _ _ (by omega) (by omega)]
  exact different n

/-- The observer gets every bit strictly east of the cut, at every time.
No effectiveness or memory bound is imposed on the decision predicate. -/
def history (cut : Int) (x : Nat) := fun t : Nat => fun j : {i : Int // cut<i} =>
  frame (row x) t j.val

theorem blind (cut : Int) : ∃ x, ¬accepts (initial x) ∧ accepts (initial (x+1)) ∧
    history cut x=history cut (x+1) := by
  let n := (-cut).toNat
  have l : ray (cutoff n)≤cut := by
    have h := rays.upper (cutoff n)
    rw [Transit.Post.base.1] at h
    unfold cutoff n at *
    omega
  refine ⟨2*n+1,odd n,?_,?_⟩
  · rw [show 2*n+1+1=2*(n+1) by omega]
    exact even _
  funext t j
  exact (boundary n t).2 _ (Int.lt_of_le_of_lt l j.property)

theorem impossible (cut : Int) :
    ¬ ∃ decideHalt : (Nat → {j : Int // cut<j} → Bool) → Prop,
        ∀ x, decideHalt (history cut x) ↔ accepts (initial x) := by
  rintro ⟨d,f⟩
  obtain ⟨x,no,yes,eq⟩ := blind cut
  apply no
  rw [← f,eq,f]
  exact yes

end Rule30.Two.Ray.Boundary
