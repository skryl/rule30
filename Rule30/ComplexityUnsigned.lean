import Rule30.ComplexityPositive

/-!
An unsigned projection to central-cell prediction. Every projected bit
is exactly zero, one, or one original input bit, even for circuits with
a NOT gate on every input. Positive refers to the wiring, not the gates.
-/
namespace Rule30.Complexity.Positive
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Control enabled relabel)
open Actions (Cell)
open Pulse.Five (Formula)
open Two.Barrington (Cycle target rank)
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
set_option Elab.async false
variable {α : Type}

def layout (z : Int) : List Bool → Plan α → Pin α
  | u,[] => if Finger.board u z then .o else .z
  | u,p::ps =>
    if z = -↑(36+9586*u.length+6555:Nat) then p
    else layout z (u++[false]) ps

theorem cell (a : α → Bool) (u : List Bool) (w : Plan α) (z : Int) :
    load a (layout z u w)=Finger.board (u++w.map (load a)) z := by
  induction w generalizing u with
  | nil =>
    rw [layout,List.map_nil,List.append_nil]
    cases Finger.board u z <;> rfl
  | cons p ps ih =>
    rw [layout,List.map_cons,Finger.only_port]
    split
    · rfl
    · rw [ih,List.append_assoc,List.singleton_append]

def tick (p : Plan α) := 12+6780*p.length
def site (p : Plan α) : Int := ↑(tick p)-↑(35+9586*p.length:Nat)

def start (p : Plan α) (a : α → Bool) : Row :=
  HiddenTile.Fir.view (Finger.board (p.map (load a))) (site p)

theorem orbit (f : Formula α) (a : α → Bool) :
    Rule30.run (start (plan f) a) (tick (plan f)) 0=f.eval a := by
  have h := Finger.physical ((plan f).map (load a))
  rw [Finger.point,Finger.ticks,List.length_map] at h
  rw [start,HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero]
  exact h.trans (answer f a)

def stencil (p : Plan α) (j : Fin (2*tick p+1)) :=
  layout (α:=α) (site p+(↑j.val-↑(tick p))) [] p

theorem central (f : Formula α) (a : α → Bool) :
    Balanced.predict (tick (plan f)) (fun j => load a (stencil (plan f) j)) = f.eval a := by
  rw [←orbit f a,Balanced.predict]
  apply light_cone
  intro z l r
  rw [Balanced.pad,dif_pos (by omega),stencil,cell,List.nil_append,start,HiddenTile.Fir.view]
  congr 2
  change (↑(z+↑(tick (plan f))).toNat : Int) - ↑(tick (plan f)) = z
  omega

theorem clockBound (f : Formula α) : tick (plan f) ≤ 97180*4^rank f := by
  have h : 3*(plan f).length+7≤43*4^rank f := bound f .a true
  unfold tick
  omega

theorem polynomial (f : Formula α) (n c : Nat) (h : 2^rank f ≤ n^c) :
    tick (plan f) ≤ 97180*n^(2*c) := by
  apply Nat.le_trans (clockBound f)
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm 2 c,Nat.pow_mul,show (4:Nat)=2^2 by decide,←Nat.pow_mul,
    Nat.mul_comm 2 (rank f),Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

variable {m : Nat}

theorem circuit (x : Fin m → Balanced.Source α) (us : List (Balanced.Layer m))
    (j : Fin m) (n c : Nat) (h : 2^us.length ≤ n^c) :
    ∃t≤97180*n^(2*c), ∃w : Fin (2*t+1) → Pin α,
      ∀ a,Balanced.predict t (fun k=>load a (w k))=Balanced.compute x a us j := by
  let f := Balanced.expand x us j
  refine ⟨tick (plan f), polynomial f n c ?_, stencil (plan f), ?_⟩
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
      (Balanced.expand_rank x us j)) h
  intro a
  rw [central]
  exact Balanced.expand_correct _ _ _ _

end Rule30.Complexity.Positive
