import Rule30.CouplerClimbTable
import Rule30.CanalClimbSupply

/-! The east end of the Climb header selects a polarity. Either
value of the last bit gives an unconditional decision. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Climb

def code (c : Bool) : Nat := if c then 0x2770 else 0x2170
def word (c : Bool) : Nat := (CanalClimb.stage 0).word+2^93*code c
def panel (c v : Bool) : Nat := word c+2^123*v.toNat

def Ready (x : Row) (b : Int) (c : Bool) :=
  Lower x b 0 ∧ Has x (b+1) 123 (word c)

variable {x : Row} {b : Int} {c : Bool}

theorem Ready.repair (h : Ready x b c) : (CanalClimb.stage 0).At x b := by
  refine ⟨h.1,?_⟩
  intro i hi
  change i<93 at hi
  have a := h.2 i (by omega)
  rw [word,Nat.add_comm,Nat.testBit_two_pow_mul_add _
    (by decide +kernel : (CanalClimb.stage 0).word<2^93),if_pos hi] at a
  exact a

theorem Ready.read (h : Ready x b c) {v : Bool} (e : x (b+124)=v) :
    Has x (b+1) 124 (panel c v) := by
  have u : word c<2^123 := by cases c <;> decide +kernel
  intro i hi
  rw [panel,Nat.add_comm,Nat.testBit_two_pow_mul_add _ u]
  split
  · exact h.2 _ (by omega)
  rw [show i=123 by omega,show b+1+↑(123:Nat)=b+124 by omega,e]
  cases v <;> decide

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem Ready.send (h : Ready x b c) (e : x (b+124)=c) :
    trace x b 0 310 ∧ Pulse (run x 310) b := by
  have w := h.read e
  cases c with
  | false =>
    have f := verified h.1 (show positive0.holds x b from ⟨0,by decide,w⟩) choose0
    rw [show positive0Path.length=310 by decide +kernel] at f
    exact ⟨f.1,f.1.2.phase (by decide),f.2⟩
  | true =>
    have f := verified h.1 (show positive1.holds x b from ⟨32,by decide,w⟩) choose1
    rw [show positive1Path.length=310 by decide +kernel] at f
    exact ⟨f.1,f.1.2.phase (by decide),f.2⟩

theorem Ready.lock (h : Ready x b c) (e : x (b+124)≠c) :
    Off x b ∧ Locked (run x 357) b 357 := by
  cases c with
  | false =>
    have w := h.read (show x (b+124)=true by cases j : x (b+124) <;> simp [j] at *)
    have f := closed h.1 (show negative0.holds x b from ⟨32,by decide,w⟩) refuse0
    rw [show negative0Path.length=357 by decide +kernel] at f
    exact f
  | true =>
    have w := h.read (show x (b+124)=false by cases j : x (b+124) <;> simp [j] at *)
    have f := closed h.1 (show negative1.holds x b from ⟨0,by decide,w⟩) refuse1
    rw [show negative1Path.length=357 by decide +kernel] at f
    exact f

end Climb
end Rule30.Coupler
