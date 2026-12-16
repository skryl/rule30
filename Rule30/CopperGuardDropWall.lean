import Rule30.CopperGuardDrop

/-!
A wide interval of complete agreement, including the stationary
detector. The competing row can be entirely arbitrary from the
emitting site eastward.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Queue.Tower.Sentry.Canal.Frontier (shield)

def backs (T : Nat) := 20+13*(T/260)
def depth (T : Nat) := T-backs T
def top (T : Nat) : Int := 41*↑(T+1:Nat)
def flank (T : Nat) := top T-41*↑(backs T)

variable {T s : Nat} {x y : Row} {u : Int}

theorem away (T : Nat) : flank T<top T-2*↑T := by unfold flank backs;omega
theorem room (a : 8192≤T) : 122*T≤129*depth T := by unfold depth backs;omega
theorem place (a : 8192≤T) : flank T-41*↑(depth T)=41 := by
  unfold flank top depth backs;omega

theorem wall (a : 8192≤T) (z : Lower x (flank T) 11)
    (j : Nat) (l : j≤122*T) : Lower (run x j) 41 (11+depth T+j) := by
  have e := (shield z (depth T)).1
  have p := Coupler.rhythm (Coupler.downstream z (depth T)) j
    (fun r h => e r (by have := room a;omega))
  rw [place a] at p
  exact p

theorem closed (a : 8192≤T) (z : Lower (run x T) (top T) 4)
    (l : s≤T) (h : top T-↑T≤u) (g : WestEqual (run x s) y u)
    (t : Nat) (e : s+t≤123*T) (i : Int) (f : i≤41) :
    run x (s+t) i=run y t i := by
  by_cases c : s+t<T
  · rw [run_add]
    exact preceding g t i (by unfold top at h;omega)
  have w : Lower (run x T) (flank T) 11 :=
    (Coupler.downstream z (backs T)).phase (by unfold backs;omega)
  have v : Lower (run y (T-s)) (flank T) 11 := by
    intro j
    rw [←preceding g (T-s) _ (by have := away T;omega),←run_add,Nat.add_sub_of_le l]
    exact w j
  let d := s+t-T
  have k : d≤122*T := by unfold d;omega
  have p := wall a w d k (41-i).toNat
  have q := wall a v d k (41-i).toNat
  have r : (41:Int)-↑(41-i).toNat=i := by omega
  rw [←run_add,show T+d=s+t by unfold d;omega,r] at p
  rw [←run_add,show T-s+d=t by unfold d;omega,r] at q
  exact p.trans q.symm

end Rule30.Copper.GuardDrop
