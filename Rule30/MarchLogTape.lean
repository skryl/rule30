import Rule30.MarchLogStore

namespace Rule30.MovingReel.March.Log
open Drive (Command)
open Echo (Agree cell route)
open Sand (Difference)
open ForwardLoom.Braid (view)
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {x y p q : Row} {a b d : Bool} {m n i j k t : Nat}

/-!
The requested headers h are answers of data-dependent gates.
The program contains their successive differences, adjusted for the
complement in the returning register and the first input bit.
-/
open Toggle (value)
variable {s r h g : Tape}

def prev (a : Bool) (h : Tape) : Nat → Bool
  | 0 => a
  | k+1 => !h k

def encode (a : Bool) (h : Tape) : Tape := fun k=>prev a h k ^^ h k
def machine (a b : Bool) (h : Tape) (n : Nat) := seed (encode a h) n a b
def record (a b : Bool) (n t : Nat) (h : Tape) : Tape :=
  fun i=>run (machine a b h n) t (pos i + t)

theorem previous (a : Bool) (p : ∀j<k,h j=g j) :
    prev a h k=prev a g k := by
  cases k with
  | zero => rfl
  | succ k => rw [prev,prev,p k (by omega)]

theorem Diff.encodeStep (w : Diff h g k) (a : Bool) :
    Diff (encode a h) (encode a g) k := by
  constructor
  · intro i l
    rw [encode,encode,previous a (show ∀j<i,h j=g j from fun j u=>w.1 j (by omega)),w.1 i l]
  rw [encode,encode,previous a w.1]
  exact fun e=>w.2 ((by decide : ∀a b c : Bool, (a ^^ b)=(a ^^ c) → b=c) _ _ _ e)

theorem generated (a b : Bool) (h : Tape) (k : Nat) :
    (value (plan (encode a h)) a b k).1=prev a h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [value,prev]
    simp only [plan,op] at ih ⊢
    rw [ih,encode]
    simp

theorem physical (a b : Bool) (h : Tape) (l : k<n) :
    Toggle.arm (plan (encode a h)) k (machine a b h n)=h k := by
  have u := Toggle.finiteRun (plan (encode a h)) n a b (show k≤n by omega)
  rw [show n-k=n-(k+1)+1 by omega,Toggle.ahead] at u
  unfold Toggle.arm machine seed
  rw [show plan (encode a h) k=Toggle.skip (plan (encode a h)) k 0 by rfl,
    Toggle.generated u.1 u.2,generated]
  change (prev a h k ^^ (prev a h k ^^ h k))=h k
  simp

theorem fresh (w : Diff h g k) (l : k<n) (a b : Bool) (t : Nat) :
    Diff (record a b n t h) (record a b n t g) k := by
  have e := (launch a b (w.encodeStep a) l).move t
  exact ⟨fun i z=>e.2 (pos i+t) (by unfold pos;omega),e.1⟩

theorem atIndex (l : k<n) (a b : Bool) (t : Nat) (p : ∀j<k,h j=g j) :
    record a b n t h k=record a b n t g k ↔ h k=g k := by
  constructor
  · intro u
    by_cases r : h k=g k
    · exact r
    exact False.elim ((fresh ⟨p,r⟩ l a b t).2 u)
  intro d
  let x : Tape := fun i=>if i=k then !(h k) else h i
  have y : Diff h x k :=
    ⟨fun i v=>by simp [x,show i≠k by omega],by simp [x]⟩
  have z : Diff g x k :=
    ⟨fun i v=>(p i v).symm.trans (y.1 i v),d ▸ y.2⟩
  exact (by decide : ∀a b c : Bool,a≠c → b≠c → a=b) _ _ _
    (fresh y l a b t).2 (fresh z l a b t).2

end Rule30.MovingReel.March.Log
