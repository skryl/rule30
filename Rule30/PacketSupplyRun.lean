import Rule30.PacketSupply

/-!
Infinite records in a single physical orbit. No finite horizon appears
in the definition of the row. A cyclic command stream can be used with
two fixed periodic tails, as proved separately.
-/
namespace Rule30.Diagonal.Packets.Supply
open Sections
open GrowingWord (append two three)

def data (p : Program) (x : Bool) := append [two,three] (updateTail x (material p 0))
def seed (p : Program) (x : Bool) := realize (data p x)
def eval (p : Program) (x : Bool) : Nat → Bool
  | 0 => x
  | k+1 => result (eval p x k) (p k).1 (p k).2

def cut (k : Nat) := 2+241*k
def scans (k : Nat) := 89*k

structure At (u : Tape) (n : Nat) (p : Program) (i : Nat) (x : Bool) : Prop where
  active : Active u n
  tail : drop u n = updateTail x (material p i)

variable {u : Tape} {n i : Nat} {p : Program} {x : Bool}

theorem At.stage (h : At u n p i x) :
    Stage u n x (p i).1 (p i).2 (material p (i+1)) := by
  have e := h.tail
  rw [unfold_material p i,sendWord,altered] at e
  exact ⟨h.active,e⟩

theorem At.here (h : At u n p i x) : u n = (true,x) := h.stage.sites.1

theorem At.next (h : At u n p i x) :
    At (powers u 89) (n+241) p (i+1) (result x (p i).1 (p i).2) :=
  ⟨h.stage.exit.1,h.stage.exit.2⟩

theorem start (p : Program) (x : Bool) : At (data p x) 2 p 0 x := by
  have g : Guarded [two,three] := by unfold Guarded;decide
  exact ⟨(guarded _ _).mp g,funext (GrowingWord.beyond _ _)⟩

theorem blank (p : Program) (x : Bool) : Blank (seed p x) := realized_blank _

theorem orbit (p : Program) (x : Bool) (k : Nat) :
    At (pairAt (seed p x) (scans k)) (cut k) p k (eval p x k) := by
  induction k with
  | zero =>
    unfold seed
    rw [show scans 0=0 by decide,realize_all]
    exact start p x
  | succ k ih =>
    rw [show scans (k+1)=scans k+89 by unfold scans;omega,
      show cut (k+1)=cut k+241 by unfold cut;omega,eval,Sweep.orbit (blank _ _)]
    exact ih.next

theorem operations (p : Program) (x : Bool) (k : Nat) :
    Stage (pairAt (seed p x) (89*k)) (2+241*k) (eval p x k)
      (p k).1 (p k).2 (material p (k+1)) := (orbit p x k).stage

/-- The row two ticks into preparation, with the register at -2.
Its right exterior above site 1 is blank. -/
def row (p : Program) (x : Bool) := run (seed p x) 2

theorem at_row (p : Program) (x : Bool) (k : Nat) :
    readAt (run (row p x) (330*k)) (-2-152*k) =
      updateTail (eval p x k) (material p k) := by
  have e := (orbit p x k).tail
  have t := funext (tailAt (seed p x) (scans k) (cut k))
  rw [show scans k+cut k=2+330*k by unfold scans cut;omega,
      show (↑(scans k):Int)-↑(cut k) = -2-152*k by unfold scans cut;omega,run_add] at t
  exact t.symm.trans e

end Rule30.Diagonal.Packets.Supply
