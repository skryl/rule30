import Rule30.QuickLibraryBraidAlarm

/-!
The finite terminating version also uses one fixed encoding and two
fixed detectors for every length. Its visit times do not enter the
encoding or the detector.
-/
namespace Rule30.Quick.Seven.Library.Braid.Cap
open Watched (pack pack_bit)
open Pulse.Deck (box boxed)

def west (n : Nat) := length n + time n - 1
def east (n : Nat) := 82*n+22

def lower (x : Row) (i : Nat) := x (-1-↑i)

def block (x : Row) (n : Nat) := List.ofFn fun i : Fin (east n) => x (↑i.val)

def machine := Pulse.Deck.Cap.machine

def encode (a : Bool) (u : List Record) :=
  let x := seed a (pad u) u.length
  box (lower x) (west u.length) (block x u.length)

private theorem pack_block (a : Bool) (s : Tape) (n : Nat) :
    let x := seed a s n
    Pulse.seed (lower x) (pack (block x n))=x := by
  simp only
  funext i
  rw [Pulse.seed]
  split
  · rw [lower,show -1-↑(-1-i).toNat=i by omega]
  rw [pack_bit]
  have l : (block (seed a s n) n).length=east n := List.length_ofFn
  by_cases b : i.toNat<east n
  · rw [List.getElem?_eq_getElem (by omega)]
    simp only [block,List.getElem_ofFn,Option.getD_some,show (↑i.toNat:Int)=i by omega]
  rw [List.getElem?_eq_none (by omega),blank a s n i (by unfold start;unfold east at b;omega)]
  rfl

theorem encoded (a : Bool) (u : List Record) :
    machine.row (encode a u)=seed a (pad u) u.length := by
  have tail (j : Nat) :
      Pulse.Deck.Cap.wall.read j=lower (seed a (pad u) u.length) (j+west u.length) := by
    rw [lower,show -1-↑(j+west u.length:Nat)=low u.length-1-↑(j+length u.length:Nat) by
      unfold low west length;omega,wall]
    change [true,false][j%2]'(by simp;omega)=decide (j%2=0)
    by_cases e : j%2=0
    · simp [e]
    simp [e,show j%2=1 by omega]
  rw [machine,Pulse.Deck.Cap.machine,encode,boxed _ _ _ tail]
  exact pack_block a (pad u) _

theorem complete (a : Bool) (u : List Record) :
    let x := machine.row (encode a u)
    let j := start u.length
    let s := pad u
    (∀ b t, (marker b).fires (run x t) ↔ t=time u.length ∧ control a s u.length=b) ∧
    (∀ m, Loaded (run x (visit u.length m)) (j+↑(visit u.length m)) a s u.length) := by
  rw [encoded]
  exact ⟨fun b t => detection a b _ _ t,fun m => (program a _ _).replay (blank _ _ _) m⟩

end Rule30.Quick.Seven.Library.Braid.Cap
