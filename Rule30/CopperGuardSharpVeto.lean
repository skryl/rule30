import Rule30.CopperGuardSharpSpeed

/-! Diagnostic stream. The eleven ticks before intervention are
retained, with no reset of the station or its history. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

open GuardFar (Quiet ray)
open Coupler.Wicket (veto)
variable {x : Row} {t n k : Nat} {i a : Int} {r z : Tape}

def trial (x : Row) (a i : Int) (k : Nat) : Tape := fun u =>
  if u<11 then record x i (11*k) u
  else record (veto (run x (11*(k+1))) a) i 0 (u-11)

theorem preceding (e : FirstLow x a (k+1)) (d : i=a+↑n) (u : Nat) (l : u<n+7) :
    record x i (11*k) u=trial x a i k u := by
  by_cases p : u<11
  · rw [trial,if_pos p]
  rw [trial,if_neg p]
  unfold record
  have f := ray e (u-11)
  rw [Nat.zero_add,show 11*k+u=11*(k+1)+(u-11) by omega,
    f.2 _ (by omega),f.2 _ (by omega)]

theorem last (e : FirstLow x a (k+1)) (d : i=a+↑n) (p : 4≤n) :
    (record x i (11*k) (n+7)).1≠(trial x a i k (n+7)).1 := by
  rw [trial,if_neg (by omega)]
  dsimp only [record]
  have f := (ray e (n+7-11)).1
  rw [Nat.zero_add,show 11*k+(n+7)=11*(k+1)+(n+7-11) by omega,
    show i-1=a+3+↑(n+7-11:Nat) by omega]
  exact f

theorem after (e : ∀u,r (11+u)=z u) (d u : Nat) :
    read r d (11+u)=read z d u := by
  induction d using Nat.strongRecOn generalizing u with
  | ind d ih =>
    match d with
    | 0 => rw [read,read,e]
    | 1 => rw [read,read,e]
    | d+2 =>
      rw [read,read,Nat.add_assoc,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem vetoHigh (a i : Int) (x : Row) (k : Nat) (d : i=a+↑n) (p : 4≤n) :
    read (trial x a i k) (n-3) 11=true := by
  have l (u : Nat) : trial x a i k (11+u)=
      record (veto (run x (11*(k+1))) a) i 0 u := by
    rw [trial,if_neg (by omega),show 11+u-11=u by omega]
  rw [show 11=11+0 by rfl,after l,value,Nat.add_zero,run,veto,if_pos (by omega)]

end Rule30.Copper.GuardSharp
