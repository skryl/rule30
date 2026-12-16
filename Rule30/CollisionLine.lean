import Rule30.CollisionTreeQuadratic

/-! Fix the second counter initially. The symbolic plan for X
then visits a single descending interval of possible first zeros.
Every unary X slot has at most two occurrences. -/
namespace Rule30.Collision.Tree.Ranges.Line
open Polynomial
variable {Q : Type}

def blank : Stack := ⟨0,0,true⟩
abbrev Band := Nat × Bool
def band (e : Entry) : Band := (e.x.used,e.x.closed)

def cover (a : Nat) : Nat → List Band
  | 0 => [(a,false)]
  | d+1 => cover (a+1) d ++ [(a,true)]

theorem length (a d : Nat) : (cover a d).length=d+1 := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => rw [cover,List.length_append,ih];rfl

theorem sealed (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Stack)
    (u : x.closed=true) (v : y.closed=true) :
    (plan p k i x y).map band=[(x.used,true)] := by
  induction k generalizing i x y with
  | zero => simp [plan,band,u]
  | succ k ih =>
    rw [plan]
    cases p i with
    | halt => simp [band,u]
    | incX j => exact ih j x.more y u v
    | incY j => exact ih j x y.more u v
    | decX a b =>
      dsimp only [debit]
      split
      · exact ih a x.less y u v
      exact ih b x y u v
    | decY a b =>
      dsimp only [debit]
      split
      · exact ih a x y.less u v
      exact ih b x y u v

theorem ordered (p : Q → Two.Instr Q) (k : Nat) (i : Q) (x y : Stack)
    (u : x.closed=false) (v : y.closed=true) :
    ∃d≤k,(plan p k i x y).map band=cover x.used d := by
  induction k generalizing i x y with
  | zero => exact ⟨0,Nat.le_refl _,by simp [plan,band,u,cover]⟩
  | succ k ih =>
    have next (j : Q) (a b : Stack) (ha : a.closed=false) (hb : b.closed=true) :
        ∃d≤k+1,(plan p k j a b).map band=cover a.used d := by
      obtain ⟨d,l,e⟩ := ih j a b ha hb
      exact ⟨d,by omega,e⟩
    rw [plan]
    cases p i with
    | halt => exact ⟨0,Nat.zero_le _,by simp [band,u,cover]⟩
    | incX j => exact next j x.more y u v
    | incY j => exact next j x y.more u v
    | decX a b =>
      dsimp only [debit]
      split
      · exact next a x.less y u v
      obtain ⟨d,l,e⟩ := ih a x.high y u v
      refine ⟨d+1,by omega,?_⟩
      rw [if_neg (by simp [u]),List.map_append,e,sealed p k b x.low y rfl v,cover]
      rfl
    | decY a b =>
      dsimp only [debit]
      split
      · exact next a x y.less u v
      exact next b x y u v

def list (p : Q → Two.Instr Q) (k : Nat) (i : Q) := plan p k i origin blank

theorem segment (p : Q → Two.Instr Q) (k : Nat) (i : Q) :
    ∃d≤k,(list p k i).map band=cover 0 d := ordered p k i origin blank rfl rfl

theorem size (p : Q → Two.Instr Q) (k : Nat) (i : Q) :
    (list p k i).length≤k+1 := by
  obtain ⟨d,l,h⟩ := segment p k i
  have a := congrArg List.length h
  rw [List.length_map,length] at a
  omega

def uses (n : Nat) (c : Band) :=
  (if c.1=n+1 then 1 else 0)+(if c.2 ∧ c.1=n then 1 else 0)
def copies (n : Nat) (l : List Band) := (l.map (uses n)).sum

theorem last (n : Nat) (c : Band) (l : List Band) :
    copies n (l++[c])=copies n l+uses n c := by
  induction l with
  | nil => simp [copies]
  | cons a l ih =>
    simp only [copies,List.map_cons,List.cons_append,List.sum_cons] at *
    rw [ih,Nat.add_assoc]

theorem count (n a d : Nat) :
    copies n (cover a d)=
      (if a=n+1 then 1 else 0)+(if a≤n ∧ n<a+d then 2 else 0) := by
  induction d generalizing a with
  | zero => simp [cover,copies,uses]
  | succ d ih =>
    rw [cover,last,ih,uses]
    dsimp only
    simp only [true_and]
    split <;> split <;> split <;> split <;> split <;> omega

theorem twice (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    copies n ((list p k i).map band)=0 ∨ copies n ((list p k i).map band)=2 := by
  obtain ⟨d,_,e⟩ := segment p k i
  rw [e,count]
  simp;omega

end Rule30.Collision.Tree.Ranges.Line
