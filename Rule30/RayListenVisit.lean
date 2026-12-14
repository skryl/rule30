import Rule30.RayListen

/-!
The first cell of the source selects the next visit. Between visits the
two registers are complemented, so a fresh write remains available for
the next gate. These are observations of a single ordinary trajectory.
-/
namespace Rule30.Listen
open Ruler (frame)
open Transit.West (tick)

abbrev Pair := Bool × Bool

def data (x : Row) (j : Int) (t : Nat) : Pair := (record x j t,frame x t (j-2))

def issue (a : Bool) (v : Pair) : Pair := (v.1 ^^ a,v.2 ^^ v.1)

def waitFor (n : Nat) (v : Pair) : Pair :=
  (v.1 ^^ decide (n%2=1),v.2 ^^ decide (n%2=1))

def step (a : Bool) (gap : Nat) (v : Pair) : Pair := waitFor gap (issue a v)

def Available (x : Row) (j : Int) (t : Nat) := frame x t j=false

def Closed (x : Row) (j : Int) (t n : Nat) :=
  ∀ i<n, frame x (t+i) j=true

structure Visit (x : Row) (j : Int) (t n : Nat) : Prop where
  low : Available x j t
  between : Closed x j (t+1) n
  next : Available x j (t+1+n)

variable {x y : Row} {j : Int} {t p n : Nat}

theorem cell (x : Row) (j : Int) (t : Nat) :
    frame x (t+1) (j-2) = (frame x t (j-2) ^^ (record x j t || frame x t j)) := by
  rw [tick,show j-2+1=j-1 by omega,show j-2+2=j by omega];rfl

theorem Available.gate (e : Available x j t) :
    data x j (t+1)=issue (frame x t (j+1)) (data x j t) := by
  unfold Available at e
  simp [data,issue,write,cell,e]

theorem Available.timing (e : Available x j t) :
    frame x (t+1) j=(frame x t (j+1) || frame x t (j+2)) := by
  unfold Available at e
  rw [tick,e]
  simp [localRule]

theorem wait_add (n : Nat) (v : Pair) :
    waitFor (n+1) v=(!(waitFor n v).1,!(waitFor n v).2) := by
  unfold waitFor
  rw [show decide ((n+1)%2=1)= !decide (n%2=1) by
    by_cases m : n%2=1
    · simp [m,show (n+1)%2=0 by omega]
    · simp [m,show (n+1)%2=1 by omega]]
  exact (show ∀ a b c : Bool, (a ^^ (!c),b ^^ (!c))=(!(a ^^ c),!(b ^^ c)) by decide) _ _ _

theorem Closed.hold (h : Closed x j t n) :
    data x j (t+n) = waitFor n (data x j t) := by
  induction n with
  | zero => simp [waitFor]
  | succ n ih =>
    rw [← Nat.add_assoc,wait_add,← ih (fun i a => h _ (by omega))]
    simp [data,write,cell,h n (by omega)]

theorem Visit.recurrence (v : Visit x j t n) :
    data x j (t+1+n)=step (frame x t (j+1)) n (data x j t) := by
  rw [v.between.hold,v.low.gate]
  rfl

theorem Visit.next_write (v : Visit x j t n) :
    let u := t+1+n
    let z := record x j (t+1)
    record x j u=(z ^^ decide (n%2=1)) ∧
    frame x (u+1) (j-2)=(frame x u (j-2) ^^ (z ^^ decide (n%2=1))) := by
  have a := congrArg Prod.fst v.between.hold
  have b := v.next
  unfold Available at b
  dsimp only
  refine ⟨a,?_⟩
  rw [cell,b,Bool.or_false]
  exact congrArg (fun z => frame x (t+1+n) (j-2) ^^ z) a

theorem Visit.immediate (v : Visit x j t n) :
    n=0 ↔ frame x t (j+1)=false ∧ frame x t (j+2)=false := by
  constructor
  · intro e
    have a := v.next
    subst n
    simpa [Available,v.low.timing] using a
  · rintro ⟨a,b⟩
    by_cases u : n=0
    · exact u
    have w := v.between 0 (by omega)
    simp [v.low.timing,a,b] at w

end Rule30.Listen
