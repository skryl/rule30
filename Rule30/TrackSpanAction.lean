import Rule30.TrackSpanSample

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! One probe and the literal header suffice for the next wait.
The observation returns none exactly at an empty launch. -/

variable (P : Word)

def fetch (j : Nat) (x : Row) :=
  let layout := shape (table P)
  Queue.Fast.fetchRaw layout (Queue.Binary.table (clock P) layout.sum x) (3*j)

def wait (j m : Nat) (x : Row) := if sample P j x then
    2^j+2^m*body (fetch P j x)
  else 3*2^j

def answer (j m : Nat) (x : Row) : Option Nat :=
  if done P j m x then none else some (wait P j m x)

def Action (x : Row) (z : Option Nat) :=
  ∃a, Center.Edge x (edge P a) ∧ answer P (rank a) a.log2 x=z

theorem read (j a : Nat) :
    fetch P j ((clock P).row a)=Queue.Binary.emit (table P) j true := by
  rw [fetch,Queue.Binary.read _ (header P),Queue.Fast.fetched,
      Queue.Binary.emit,Queue.production]
  rfl

theorem action (a : Nat) (z : Option Nat) :
    Action P ((clock P).row a) z ↔ answer P (rank a) a.log2 ((clock P).row a)=z := by
  constructor
  · rintro ⟨b,g,h⟩
    rwa [exposed P g] at h
  exact fun h => ⟨a,visible P a,h⟩

theorem duration (j : Nat) {b : Bool} {w : Word} (l : Closed (b::w)) :
    wait P j (age j (b::w)).log2 ((clock P).row (age j (b::w))) =
      Queue.Binary.cost (table P) j b w := by
  rw [wait,query,read,top l,Queue.Binary.cost,Queue.Binary.pop]
  cases b
  · rw [show Queue.Binary.emit (table P) j false=[] from rfl,Queue.Binary.body]
    simp [Nat.mul_comm]
  simp only [List.headD_cons,if_true,Nat.mul_one]
  rw [show j+(w.length+2)=j+1+w.length+1 by omega,Nat.pow_succ]

theorem consume (j : Nat) {b : Bool} {w : Word} (l : Closed (b::w)) (z : Option Nat) :
    Action P ((clock P).row (age j (b::w))) z ↔
      some (Queue.Binary.cost (table P) j b w)=z := by
  rw [action,bottom,answer,if_neg (mt (inspect P l j).mp (by simp)),duration P j l]

theorem finish (j : Nat) (z : Option Nat) :
    Action P ((clock P).row (age j [])) z ↔ none=z := by
  rw [action,bottom,answer,if_pos ((inspect P (Or.inl rfl) j).mpr rfl)]

end Rule30.TrackSignal.Span
