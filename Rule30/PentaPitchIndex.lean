import Rule30.PentaPitchSlot
import Rule30.PentaIndex

namespace Rule30.Penta.Pitch
open Rule30.Two.Feedback
open Five (Device Live Held eval act compose)
open Tern (phase Bits)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y z : Row} {q b r t : Bool} {s : Digit} {i k R : Nat}
open Triad (Token)
open Counter (Program)
variable {Q : Type} {p : Program Q}

structure Code (Q : Type) where
  size : Nat
  large : 2≤size
  stride : size%5=1
  pos : Token Q → Nat
  index : Nat → Option (Token Q)
  bound : ∀a,pos a<size
  recover : ∀a,index (pos a)=some a
  spacing : ∀a,pos a%5=0

def table (n : Nat) : List (Token (Fin n)) :=
  (Counter.alphabet n).flatMap fun a => [.base a,.relay a,.clear a]

theorem member {n : Nat} (a : Token (Fin n)) : a∈table n := by
  cases a with
  | base a | relay a | clear a =>
    exact List.mem_flatMap.mpr ⟨a,Counter.member a,by simp⟩

def alphabet (n : Nat) : Code (Fin n) where
  size := 5*(table n).length+6
  large := by omega
  stride := by omega
  pos a := 5*(table n).idxOf a
  index i := (table n)[i/5]?
  bound := by
    intro a
    have := List.idxOf_lt_length (member a)
    omega
  recover := by
    intro a
    rw [show 5*(table n).idxOf a / 5=(table n).idxOf a by omega]
    exact Rule30.Penta.index (member a)
  spacing := by intro;omega


end Rule30.Penta.Pitch
