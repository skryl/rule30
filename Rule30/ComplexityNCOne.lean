import Rule30.ComplexityWiring
import Rule30.ComplexityPhysical
import Rule30.HiddenTileFirCore
import Rule30.Locality

/-!
Ordinary central-cell prediction on an explicit odd-length binary string.
No quantifier, state decoder or position-dependent output convention is
part of the prediction problem. The layout is chosen before the assignment.
-/
namespace Rule30.Complexity.Balanced
open Actions
open Actions.Gate
open Pulse.Five (Formula)
open Two.Barrington (Cycle target)
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option Elab.async false
variable {α : Type}
open Two.Barrington (rank)

def tick (f : Formula α) : Nat := 14724*(program f).length+2

def point (f : Formula α) : Int := ↑(tick f)-↑(11+20440*(program f).length:Nat)

def initial (f : Formula α) (a : α → Bool) : Row :=
  HiddenTile.Fir.view (frame (program f) a) (point f)

theorem raw (f : Formula α) (a : α → Bool) :
    Rule30.run (frame (program f) a) (tick f) (point f) = f.eval a := by
  have t := Actions.physical (issue a (program f))
  obtain ⟨w,v,_⟩ := cost a (program f) 2
  rw [v,w,answer,show 12*(1227*(program f).length)+2=tick f by unfold tick;omega] at t
  exact t

theorem origin (f : Formula α) (a : α → Bool) :
    Rule30.run (initial f a) (tick f) 0 = f.eval a := by
  rw [initial,HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero,raw]

theorem projection (f : Formula α) (z : Int) :
    (∃b, ∀a,initial f a z=b) ∨ (∃k neg, ∀a,initial f a z=(a k ^^ neg)) :=
  signed _ (point f+z)

def pad (t : Nat) (w : Fin (2*t+1) → Bool) : Row := fun z =>
  if h : -↑t≤z ∧ z≤↑t then w ⟨(z+↑t).toNat,by omega⟩ else false

def predict (t : Nat) (w : Fin (2*t+1) → Bool) : Bool := Rule30.run (pad t w) t 0

def stencil (f : Formula α) (j : Fin (2*tick f+1)) : Wire α :=
  wire (program f) (point f+(↑j.val-↑(tick f)))

theorem projects (f : Formula α) (a : α → Bool) :
    predict (tick f) (fun j => (stencil f j).read a) = f.eval a := by
  rw [←origin f a,predict]
  apply light_cone
  intro z l r
  rw [pad,dif_pos (by omega),stencil,read,initial,HiddenTile.Fir.view]
  congr 2
  change (↑(z+↑(tick f)).toNat : Int) - ↑(tick f) = z
  omega

theorem clockBound (f : Formula α) : tick f ≤ 78528*4^rank f := by
  have h : 3*(program f).length+4≤16*4^rank f := bound f .a true
  unfold tick
  omega

theorem polynomial (f : Formula α) (n c : Nat) (h : 2^rank f ≤ n^c) :
    tick f ≤ 78528*n^(2*c) := by
  apply Nat.le_trans (clockBound f)
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm 2 c,Nat.pow_mul,show (4:Nat)=2^2 by decide,←Nat.pow_mul,
    Nat.mul_comm 2 (rank f),Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

end Rule30.Complexity.Balanced
