import Rule30.ForwardLoomBobbinIndependent

/-! A uniform action selected by a binary phase history. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word)

def value (x : Bool) : Digit := if x then 1 else 0
def digits (xs : Word) := xs.map value

theorem digits.length (u : Word) : (digits u).length=u.length := List.length_map _
theorem digits.join (u v : Word) : digits (u++v)=digits u++digits v := List.map_append


theorem choose.bit (x : Bool) (u v xs : Tape) (k : Nat) (l : xs.length=k) :
    act (choose k u v) (value x::xs)=value x::act (if x then v else u) xs := by
  have e := select k u v xs l
  cases x
  · exact e.1
  exact e.2

def switch (k : Nat) (f : Word → Tape) : Nat → Tape
  | 0 => f []
  | n+1 => choose (n+k) (switch k (fun xs=>f (false::xs)) n)
      (switch k (fun xs=>f (true::xs)) n)

theorem switch.run (k n : Nat) (f : Word → Tape) (u : Word) (xs : Tape)
    (m : u.length=n) (l : xs.length=k) :
    act (switch k f n) (digits u++xs)=digits u++act (f u) xs := by
  induction u generalizing n f with
  | nil => subst n;rfl
  | cons x u ih =>
    subst n
    rw [List.length_cons,switch,digits,List.map_cons,←digits,List.cons_append,
      choose.bit _ _ _ _ _ (by rw [List.length_append,digits.length,l])]
    cases x
    · exact congrArg (List.cons _) (ih _ _ rfl)
    exact congrArg (List.cons _) (ih _ _ rfl)

theorem root (p : Digit) (xs : Tape) : act d (p::xs)=(p+1)::xs := by
  rw [act]
  change (p+1)::act [] xs=_
  rw [none]

theorem translateBy (p r : Digit) (xs : Tape) :
    act (rep d r.val) (p::xs)=(p+r)::xs := by
  have z : ∀j : Digit,j+0=j := by decide
  have e : ∀r : Digit,r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide
  have c (j l : Digit) : j+l+1=j+(l+1) := by decide +revert
  rcases e r with rfl|rfl|rfl|rfl|rfl
  · change act [] (p::xs)=_;rw [none,z]
  · change act (rep d 1) (p::xs)=_;rw [rep,append,root,rep,none]
  · change act (rep d 2) (p::xs)=_;simp only [rep,append,none,root,c];rfl
  · change act (rep d 3) (p::xs)=_;simp only [rep,append,none,root,c];rfl
  change act (rep d 4) (p::xs)=_;simp only [rep,append,none,root,c];rfl

def controlled (n k : Nat) (f : Word → Digit) :=
  switch (k+1) (fun u=>rep d (f u).val) n

theorem controlled.run (n k : Nat) (f : Word → Digit) (u : Word)
    (p : Digit) (xs : Tape) (m : u.length=n) (l : xs.length=k) :
    act (controlled n k f) (digits u++p::xs)=digits u++(p+f u)::xs := by
  rw [controlled,switch.run _ _ _ _ _ m (by rw [List.length_cons,l]),translateBy]

end Rule30.ForwardLoom.Bobbin.Fifo.Action
