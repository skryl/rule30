import Rule30.CouplerInterruptRead
import Rule30.CanalClimbSeal

/-! Both bit values occur on indefinitely quiet references with
identical periodic backgrounds. Write the comparison as initial data. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open CanalClimb.Return

def rounds (v : Bool) : Nat := if v then 2 else 3

def source (v : Bool) : Nat :=
  if v then exampleWord true else
    0x3c796e19bdb059fa616975539069832e12569b529cb6233bcda8e917e13a066d64fe77d9b70976583e1352db3117866bfd8a529c

def ending (v : Bool) : Nat :=
  if v then horizon else
    0x3c26a5b6622f0cd7fb14a538f3f95bdee68e07a4211d69845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4d

def reference (v : Bool) := lay 0 0 (source v)

set_option exponentiation.threshold 512
set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

theorem prepared (v : Bool) :
    trace (reference v) 0 0 (16*rounds v) ∧
    run (reference v) (16*rounds v)=lay (123*↑(rounds v)) 0 base := by
  have q : ∀ b : Bool, inspect (fun _ w => w==ending b) (16*rounds b) 0 (source b)=true :=
    by decide +kernel
  obtain ⟨h,y,e,r⟩ := inspected (q v) 0
  rw [beq_iff_eq.mp e] at r
  refine ⟨h,?_⟩
  rw [reference,r]
  have l : Lower (lay 0 (0+16*rounds v) (ending v)) 0 (0+3*rounds v) :=
    (lower 0 (0+16*rounds v) (ending v)).phase (by cases v <;> decide)
  have k := (MovingLink.Course.extend (p:=0) (3*rounds v) l).mpr
  rw [show (0:Int)+41*↑(3*rounds v:Nat)=123*↑(rounds v) by omega] at k
  have m : ∀ b : Bool, ∀ j : Fin (41*(3*rounds b)),
      (ending b).testBit j.val=ground 0 (41*(3*rounds b)-1-j.val) := by decide +kernel
  have g := k (fun i => (upper ..).trans (m v i))
  funext i
  by_cases a : i≤123*↑(rounds v)
  · obtain ⟨z,rfl⟩ : ∃ z : Nat, i=123*↑(rounds v)-↑z :=
      ⟨(123*↑(rounds v)-i).toNat,by omega⟩
    rw [g,lower]
  obtain ⟨z,rfl⟩ : ∃ z : Nat, i=123*↑(rounds v)+1+↑z :=
    ⟨(i-123*↑(rounds v)-1).toNat,by omega⟩
  rw [upper,show (123:Int)*↑(rounds v)+1+↑z=0+1+↑(123*rounds v+z:Nat) by omega,upper,
    ←Nat.testBit_shiftRight,show ending v >>> (123*rounds v)=base by cases v <;> decide +kernel]

theorem both (v : Bool) : Two (reference v) 0 ∧ Off (reference v) 0 ∧
    reference v (0+108)=v := by
  obtain ⟨h,r⟩ := prepared v
  have c : CanalClimb.Installed (reference v) 0 (rounds v) := by
    rw [CanalClimb.Installed,Int.zero_add,r]
    exact ⟨lower _ _ _,fun i _ => (upper _ _ _ i).symm⟩
  have s := two_remain (k:=0) c (by cases v <;> decide)
  rw [show 16*0=0 by decide,run,show (0:Int)+123*↑(0:Nat)=0 by decide] at s
  refine ⟨s,h.off ?_,?_⟩
  · rw [r]
    intro j t
    have g := low (123*↑(rounds v)) (3*rounds v+j) t
    rwa [show (123:Int)*↑(rounds v)-41*↑(3*rounds v+j:Nat)=0-41*↑j by omega] at g
  rw [reference,show (0:Int)+108=0+1+↑(107:Nat) by omega,upper]
  cases v <;> decide +kernel

theorem comparison (a v : Bool) :
    (∃ t, hit (run (select (reference a) 0 v) t) 0) ↔ a=v := by
  obtain ⟨h,u,e⟩ := both a
  simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,e] using h.detector u v 0

end Interrupt
end Rule30.Coupler
