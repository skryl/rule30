import Rule30.CouplerInterruptTwo

/-! Both possible 112-bit prefixes occur on ordinary initial rows
with periodic backgrounds. Thus site 108 is genuinely free to vary. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt

def exampleWord (v : Bool) : Nat :=
  if v then
    0x784b155442efad9c6413b3406c3a47ca900b5f85f9fea1c720e583e1352db3117866bfd8a529c
  else
    0xf85c4ab199c624276233bcda8e917e13a066d64fe77d9b70976583e1352db3117866bfd8a529c

def exampleRow (d : Int) (v : Bool) := lay d 0 (exampleWord v)

private def reachesSix (_ w : Nat) := (w%2^339)==horizon

set_option exponentiation.threshold 512
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem two_examples (d : Int) (v : Bool) : Two (exampleRow d v) d := by
  have q : ∀ u : Bool, inspect reachesSix 32 0 (exampleWord u)=true := by decide +kernel
  obtain ⟨a,z,e,r⟩ := inspected (q v) d
  rw [reachesSix,beq_iff_eq] at e
  have h : Has (run (exampleRow d v) 32) (d+1) 339 horizon := by
    intro i hi
    rw [exampleRow,r,upper,←e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  rw [show horizon=Plan.Packed.join 1 246 naturalSix (CanalClimb.stage 0).word by
    decide +kernel] at h
  obtain ⟨p,w⟩ := Has.split (n:=246) (m:=93) h
  rw [show d+1+↑(246:Nat)=d+246+1 by omega] at w
  refine ⟨?_,w⟩
  have c := (MovingLink.Course.extend (p:=0) 6 (a.2.phase (by decide))).mpr
  rw [show d+41*↑(6:Nat)=d+246 by omega] at c
  exact c fun i => (p i.val i.isLt).symm.trans (six i.val i.isLt)

theorem sharp (d : Int) (v : Bool) :
    Two (exampleRow d v) d ∧ exampleRow d v (d+108)=v := by
  refine ⟨two_examples d v,?_⟩
  rw [exampleRow,show d+108=d+1+↑(107:Nat) by omega,upper]
  cases v <;> decide +kernel

end Interrupt
end Rule30.Coupler
