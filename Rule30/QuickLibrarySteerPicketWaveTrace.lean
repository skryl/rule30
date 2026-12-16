import Rule30.QuickLibrarySteerPicketRimReach

namespace Rule30.Quick.Seven.Library.Steer.Picket.Wave
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Certify a pin's first low or an infinite high trace. An
infinite trace follows from a finite prefix reaching rank zero
in Vault's checked tree. -/

def finalZero : Tree → Bool
  | .leaf 0 => true
  | _ => false

def trace (locked : Bool) : Nat → Nat → Nat → Bool
  | 0,p,z =>
    if locked then finalZero (follow 47 r0 (z >>> (p-2))) else !z.testBit p
  | n+1,p,z => z.testBit p && trace locked n (p-4) (evolve z 4)

variable {x : Row} {n p z m : Nat}

theorem stays (h : Head x) (e : budget x=0) : silent x := by
  intro n
  induction n generalizing x with
  | zero =>
    have g := classify h
    split at g
    · assumption
    omega
  | succ n ih =>
    have q : x 2=true := by
      have g := classify h
      split at g
      · assumption
      omega
    have a := spend h q
    rw [show 4*(n+1)=4+4*n by omega,run_add]
    exact ih (h.next q) (by omega)

theorem shut (h : Head x) (a : Has x 0 47 z)
    (q : finalZero (follow 47 r0 z)=true) : silent x := by
  apply stays h
  rw [budget,walk _ _ _ a]
  cases e : follow 47 r0 z with
  | leaf d =>
    rw [e] at q
    cases d
    · rfl
    contradiction
  | node => rw [e] at q;contradiction

theorem traced {locked : Bool} (h : Head x) (a : Has x (2-(p:Int)) m z)
    (l : 4*n+2≤p) (r : p+4*n+45≤m) (q : trace locked n p z=true) :
    if locked then silent x else trip x n := by
  induction n generalizing x p z m with
  | zero =>
    rw [trace] at q
    split at q
    · rename_i b
      rw [if_pos b]
      apply shut h _ q
      intro i u
      rw [Nat.testBit_shiftRight,a _ (by omega)]
      congr 1;omega
    rename_i b
    rw [if_neg b]
    have e := a p (by omega)
    rw [show (2:Int)-↑p+↑p=2 by omega] at e
    rw [Bool.not_eq_true'] at q
    exact ⟨fun k d => by omega,e.symm.trans q⟩
  | succ n ih =>
    rw [trace,Bool.and_eq_true] at q
    have b : x 2=true := by
      have v := a p (by omega)
      rw [show (2:Int)-↑p+↑p=2 by omega] at v
      exact v.symm.trans q.1
    have u := a.after (m:=m-8) 4 (by omega)
    rw [show (2:Int)-↑p+↑(4:Nat)=2-↑(p-4:Nat) by omega] at u
    have e := ih (h.next b) u (by omega) (by omega) q.2
    split at e
    · rename_i d
      rw [if_pos d]
      intro k
      cases k with
      | zero => exact b
      | succ k =>
        rw [show 4*(k+1)=4+4*k by omega,run_add]
        exact e k
    rename_i d
    rw [if_neg d]
    exact trip.prev b e

end Rule30.Quick.Seven.Library.Steer.Picket.Wave
