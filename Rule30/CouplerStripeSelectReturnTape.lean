import Rule30.CouplerStripeSelectReturnSkip

/-! Combine ordinary writes and recovered addresses in arbitrary finite orders. Only the layout and operands enter the passive tape. -/
namespace Rule30.WriteChain.Select.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Switch.Register (right advance Shared)

inductive Op where
  | put (n : Nat) (r : Record)
  | recall (n m : Nat) (p : Bool)

def size : List Op → Int
  | [] => 1
  | .put n _::xs => port (size xs) n
  | .recall n m _::xs => place (size xs) n m

def tape : List Op → Row
  | [] => blanks
  | .put n r::xs => Code.build (tape xs) (size xs) r n
  | .recall n m p::xs => load (tape xs) (size xs) n m p

def seed (xs : List Op) (b : Bool) : Row := fun k =>
  if k<0 then false else
  if k<size xs then tape xs k else
  if k=size xs then b else decide (k=size xs+1)

def start (x : Row) (xs : List Op) (b : Bool) := Dock x (tape xs) (size xs) b

def ticks : Op → Nat
  | .put n _ => delay n
  | .recall n m _ => wait n m

def result : Op → Bool → Bool
  | .put _ r,b => emit r b
  | .recall _ _ p,b => value p b

theorem positive (xs : List Op) : 1≤size xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    cases a with
    | put n _ => rw [size,port];omega
    | recall n m _ =>
      have e := large n
      rw [size,place,port,port]
      omega

theorem space (xs : List Op) : tape xs (size xs-1)=false := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases a with
    | put n r => exact shielded (tape xs) (size xs) r n
    | recall n m p =>
      rw [size,tape,load,place,shielded]

theorem loaded (xs : List Op) (b : Bool) : start (seed xs b) xs b := by
  have e := positive xs
  refine ⟨?_,?_,?_⟩
  · intro k l u
    rw [seed,if_neg (by omega),if_pos u]
  · rw [seed,if_neg (by omega),if_neg (by omega),if_pos rfl]
  rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_true rfl]

theorem finite (xs : List Op) (b : Bool) (k : Int)
    (h : k<0 ∨ size xs+1<k) : seed xs b k=false := by
  rw [seed]
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem only (xs : List Op) (k : Int) :
    (seed xs false k ^^ seed xs true k)=decide (k=size xs) := by
  have a := positive xs
  rw [seed,seed]
  split
  · rw [decide_eq_false (by omega)];rfl
  split
  · rw [Bool.xor_self,decide_eq_false (by omega)]
  split
  · rw [decide_eq_true (by omega)];rfl
  rw [Bool.xor_self,decide_eq_false (by assumption)]

theorem step {x : Row} {xs : List Op} {a : Op} {b : Bool}
    (h : start x (a::xs) b) : start (right x (ticks a)) xs (result a b) := by
  have l := positive xs
  cases a with
  | put n r =>
    unfold start at h
    rw [size,tape] at h
    exact h.next (by omega)
  | recall n m p => exact (send _ _ _ n m p b l (space xs) h).2.2.2.2

end Rule30.WriteChain.Select.Return
