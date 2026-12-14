import Rule30.QuickLabel

/-!
The log is a certificate for all the tagged transfers in a finite
time interval. It records the actual word and the round of each tag.
An empty list therefore certifies silence, even at intermediate ticks.
-/
namespace Rule30.Quick.Label

open Return (start resume Safe leap)

/-- Round j of a phase-four start is observed at tick 4+8j. -/
def tick (j : Nat) := 4 + 8*j
def captured (j : Nat) := 8*(j+1)
abbrev Entry := Nat × Nat

def entries (x s : Nat) : Nat → List Entry
  | 0 => []
  | k+1 =>
    let rest := entries (leap x) (s+1) k
    if tag x then (s,x)::rest else rest

def log (x n : Nat) := entries (resume x) 0 n

def sent (z : Nat) (v : Bool) := capture (sweep z 4) v

def single (l : List Entry) (b : Bool) :=
  match l with
  | [(_,y)] => y.testBit 3 == b
  | _ => false

/-- Inspect the first tag and continue with the value supplied at +4.
The continuation must give exactly one more tag before the deadline. -/
def check (x n : Nat) (a v b : Bool) :=
  match log x n with
  | [] => false
  | (i,z)::_ => (z.testBit 3 == a) && single (log (sent z v) (n-(i+1))) b

private theorem shifted (x n : Nat) : word (Quick.next x) n=word x (n+1) := by
  rw [Nat.add_comm n,word_add];rfl

private theorem located (x s n i z : Nat) :
    (i,z)∈entries x s n ↔ s≤i ∧ i<s+n ∧ z=word x (i-s) ∧ tag z=true := by
  induction n generalizing x s with
  | zero => simp [entries];omega
  | succ k ih =>
    rw [entries]
    by_cases lt : s<i
    · have a : (i,z)≠(s,x) := by intro h;have := congrArg Prod.fst h; simp at this; omega
      have f : (i,z)∈entries (leap x) (s+1) k ↔
          s≤i ∧ i<s+(k+1) ∧ z=word x (i-s) ∧ tag z=true := by
        rw [ih,Return.leap_eq,shifted,show i-(s+1)+1=i-s by omega]
        simp only [show s+1≤i by omega,show s≤i by omega,
          show s+1+k=s+(k+1) by omega]
      split
      · rw [List.mem_cons,or_iff_right a];exact f
      · exact f
    have f : (i,z)∉entries (leap x) (s+1) k := fun h => by
      have := ((ih _ _).mp h).1;omega
    by_cases eq : i=s
    · subst i
      by_cases same : z=x
      · subst z;split <;> rename_i ht <;> simp [f,word,ht]
      · split <;> simp [f,word,same]
    have a : (i,z)≠(s,x) := fun h => eq (congrArg Prod.fst h)
    split <;> simp [a,f,show ¬s≤i by omega]

private theorem least {x s n i z : Nat} {ys : List Entry}
    (e : entries x s n=(i,z)::ys) {j w : Nat} (a : (j,w)∈entries x s n) : i≤j := by
  induction n generalizing x s with
  | zero => contradiction
  | succ n ih =>
    have l := ((located _ _ _ _ _).mp a).1
    rw [entries] at e a
    by_cases p : tag x=true
    · rw [if_pos p] at e
      have u := congrArg Prod.fst (List.cons.inj e).1
      change s=i at u
      omega
    rw [if_neg p] at e a
    exact ih e a

theorem member {x n i z : Nat} :
    (i,z)∈log x n ↔ i<n ∧ z=word (resume x) i ∧ tag z=true := by
  simp [log,located]

theorem head {x n i z : Nat} {ys : List Entry} (e : log x n=(i,z)::ys) :
    i<n ∧ z=word (resume x) i ∧ tag z=true ∧
      ∀ j<i, tag (word (resume x) j)=false := by
  obtain ⟨u,p,t⟩ := member.mp (show (i,z)∈log x n from by rw [e];simp)
  refine ⟨u,p,t,?_⟩
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.not_le_of_lt hj (least e (j:=j) (w:=word (resume x) j)
    (member.mpr ⟨by omega,rfl,h⟩))

theorem one {l : List Entry} {b : Bool} (a : single l b=true) :
    ∃ i z, l=[(i,z)] ∧ z.testBit 3=b := by
  match l with
  | [] => contradiction
  | [(i,z)] => exact ⟨i,z,rfl,beq_iff_eq.mp a⟩
  | _::_::_ => contradiction

end Rule30.Quick.Label
