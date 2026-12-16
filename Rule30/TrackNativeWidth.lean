import Rule30.TrackNativeDepth

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

theorem deep (u : Word) (j : Nat) (l : 3≤j) : j+3≤depth u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases f : 3≤j
    · have := growing u (show j<j+1 by omega)
      specialize ih f
      omega
    rw [show j+1=3 by omega]
    apply Nat.le_of_not_gt
    intro h
    have g := ruler u (2^3) (Nat.two_pow_pos 3)
    rw [levelAt] at g
    apply g.1
    have e := period u (depth u 3) (by omega)
    rw [bit,bit,Ruler.frame,Ruler.frame,run,Int.natCast_zero,Int.add_zero] at e
    exact e


def gap (u : Word) (j : Nat) := depth u (j+1)-2*pad u
def flight (u : Word) (j : Nat) := (gap u j+1)/2
def boundary (u : Word) (a : Nat) := (a:Int)-↑(pad u)
def start (u : Word) (a j : Nat) := (pad u:Int)-↑(depth u (j+1))+↑a
def site (u : Word) (a j : Nat) := start u a j+↑(flight u j)

variable {u : Word} {k j a : Nat}

def Wide (u : Word) (j : Nat) := 2*pad u<depth u (j+1)

theorem wide (h : u≠[]) (g : u.length≤k) : Wide u (3*k) := by
  have w : u.length>0 := List.length_pos_iff.mpr h
  have := deep u (3*k+1) (by omega)
  unfold Wide pad;omega

theorem timing (l : Wide u j) :
    0<flight u j ∧ flight u j≤2^(j+1) ∧
    (gap u j=2*flight u j ∨ gap u j+1=2*flight u j) := by
  have y := near u (j+1)
  unfold Wide at l
  unfold flight gap;omega

theorem source (l : Wide u j) :
    start u a j=boundary u a-↑(gap u j) := by
  unfold Wide at l;unfold start boundary gap;omega

end Rule30.TrackNative
