import Rule30.ForwardLoomPairSource
import Rule30.ForwardLoomSwitchBlock

/-! A 00 token exchanges the two nonreporting states. A 11 token
needs the right phase or it reaches the marked slot. After this
pass any unsolved trailing output is a power of 00 or 0011. -/
namespace Rule30.ForwardLoom.PairRead
open Switch (State)

def pair (b : Bool) : Word := [b,b]
def expand (v : Word) := v.flatMap pair

def start (p : Phase) : State :=
  if p=0 ∨ p=3 then .second else .third

def turn : State → Bool → State
  | .first, _ => .first
  | .second, _ => .third
  | .third, true => .first
  | .third, false => .second

def pending (p : Phase) (n : Nat) := copies (if p.val%2=0 then unit else zero) n

def fires (s : State) (p : Phase) (v : Word) (n : Nat) :=
  s=.first ∨ s=.second ∧ p.val%2=0 ∧ (0<n ∨ true∈v)

theorem absorbed (w : Word) : w.foldl turn .first=.first := by
  induction w with
  | nil => rfl
  | cons q w ih => exact ih

theorem phases (p : Phase) : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by
  revert p
  decide

theorem rest (p : Phase) (n : Nat) :
    Reach p (pending p n) ↔ fires (start p) p [] n := by
  rcases phases p with rfl|rfl|rfl|rfl
  · cases n
    · exact iff_of_false (empty _) (by simp [fires,start])
    exact iff_of_true (strikes _) (Or.inr ⟨rfl,rfl,Or.inl (by omega)⟩)
  · exact iff_of_false (silent _ _) (by simp [fires,start])
  · cases n
    · exact iff_of_false (empty _) (by simp [fires,start])
    exact iff_of_false (unmarked _) (by simp [fires,start])
  exact iff_of_false (silent _ _) (by simp [fires,start,show (3:Fin 4).val=3 by decide])

theorem single (p : Phase) (b : Bool) (w : Word) :
    Reach p (pair b++w) ↔ turn (start p) b=.first ∨
      Reach (p+2) (w++pending p b.toNat) := by
  rcases phases p with rfl|rfl|rfl|rfl <;> cases b <;>
    simp only [pair,List.cons_append,List.nil_append,pop] <;>
    simp [Plan.Target.emit,goal,prog,start,turn,pending,copies,unit,one,zero,
      show (3:Fin 4).val=3 by decide,show (2:Fin 4).val=2 by decide] <;> rfl

theorem join (p : Phase) (n : Nat) (b : Bool) :
    pending p n++pending p b.toNat=pending (p+2) (n+b.toNat) := by
  have a : (p+2).val%2=p.val%2 := by revert p;decide
  rw [pending,pending,pending,a]
  cases b <;> simp [copies_add,copies]

theorem pairs (v : Word) (p : Phase) (n : Nat) :
    Reach p (expand v++pending p n) ↔ fires (v.foldl turn (start p)) p v n := by
  induction v generalizing p n with
  | nil => exact rest p n
  | cons b v ih =>
    rw [expand,List.flatMap_cons,List.append_assoc,single,List.append_assoc,join]
    change _ ∨ Reach (p+2) (expand v++pending (p+2) (n+b.toNat)) ↔ _
    rw [ih,List.foldl_cons]
    rcases phases p with rfl|rfl|rfl|rfl <;> cases b <;>
      simp [fires,start,turn,absorbed,show (3:Fin 4).val=3 by decide,
        show (2:Fin 4).val=2 by decide]

theorem tokens (v : Word) (p : Phase) :
    Reach p (expand v) ↔ fires (v.foldl turn (start p)) p v 0 := by
  simpa [pending,copies] using pairs v p 0

end Rule30.ForwardLoom.PairRead
