import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffRange
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffCycle

/-!
A choice of at most 53 passive spacers works for every
header fee and every threshold through eight. The choice depends
on neither input pins nor values. Both operands are positive pins.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Rule30.Complexity
open Positive (Pin)
open Cascade (Header)

namespace Duplex
open Wheel
variable {α : Type} {h : Header α} {p : Nat}

def device (h : Header α) (k p : Nat) (d : Bool) : Kit α :=
  ⟨h,panel (!d),k,p⟩

def port (h : Header α) (k p : Nat) (d : Bool) := (device h k p d).port

structure Tuned (h : Header α) (k p : Nat) : Prop where
  bound : p≤53
  equal : ∀i<27,port h k p true i=port h k p false i
  input : ∀d,port h k p d 27=d
  operand : ∀d,port h k p d 28=false

theorem closes (b : Bool) : turn (home b) 4096=home b := by
  have e := Wheel.covered.done
  obtain ⟨u,v⟩ := spinAt Wheel.start 4096
  rw [e] at u v
  cases b
  · exact u.symm
  exact v.symm

theorem given (l : k≤8)
    (a : (m+(h.fee+976+3*p+(k+1)))%4096=0) (d : Bool) :
    Alike (port h k p d) (load (turn (home (!d)) m)).testBit := by
  have u := inverse (n:=h.fee+976) (j:=p) (closes (!d)) a (fromLaunch (!d) l)
  rw [show h.fee+976+3*p=h.fee+3*p+976 by omega] at u
  exact load_ok u

theorem tune (h : Header α) (k : Nat) (l : k≤8) : ∃p,Tuned h k p := by
  obtain ⟨p,pb,m,u,e⟩ := align Wheel.checked (h.fee+976+(k+1))
  rw [show h.fee+976+(k+1)+3*p=h.fee+976+3*p+(k+1) by omega] at e
  have g := given (h:=h) (p:=p) (k:=k) l e
  simp only [ready,calibrated,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at u
  obtain ⟨⟨⟨⟨e,a⟩,b⟩,c⟩,d⟩ := u
  refine ⟨p,pb,?_,?_,?_⟩
  · intro i r
    have z := congrArg (fun x : Nat => x.testBit i) e
    dsimp only at z
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true r,
      Bool.true_and,Bool.true_and] at z
    exact (g true i (by omega)).trans (z.trans (g false i (by omega)).symm)
  · intro x
    cases x
    · exact (g false 27 (by decide)).trans b
    exact (g true 27 (by decide)).trans a
  intro x
  cases x
  · exact (g false 28 (by decide)).trans d
  exact (g true 28 (by decide)).trans c

end Duplex

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
