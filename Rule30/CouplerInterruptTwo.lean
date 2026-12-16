import Rule30.CouplerInterruptTwoTable
import Rule30.CouplerInterruptCycle

/-! Two remaining cycles fix the first 107 sites. A constant low
at the interrupt site suffices without reading any reference bit. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt

def Two (x : Row) (d : Int) :=
  (CanalClimb.stage 0).At (run x 32) (d+246)

def horizon : Nat :=
  0x784d4b6cc45e19aff6294a71e7f2b7bdcd1c0f48423ad308be73a52ecec1ce5ef1393139e10de7ede719c
def naturalSix : Nat :=
  0x1e7f2b7bdcd1c0f48423ad308be73a52ecec1ce5ef1393139e10de7ede719c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem six (i : Nat) (h : i<246) :
    naturalSix.testBit i=ground 0 (245-i) := by
  have q : ∀ j : Fin 246, naturalSix.testBit j.val=ground 0 (245-j.val) := by
    decide +kernel
  exact q ⟨i,h⟩

variable {x : Row} {d : Int} {n k : Nat}

theorem Two.next (h : Two x d) : Continuation x d := by
  have a := CanalClimb.turnback (t:=16) (d:=d+246) h
  rwa [show d+246-123=d+123 by omega] at a

theorem Two.initial (h : Two x d) : (catalog 0).holds (run x 32) d := by
  have a : Has (run x 32) (d+1) 246 naturalSix := by
    intro i hi
    rw [show d+1+↑i=d+246-↑(245-i:Nat) by omega,h.1]
    exact six i hi
  have e := h.2
  rw [show d+246+1=d+1+↑(246:Nat) by omega] at e
  have g := a.append e
  rw [show Plan.Packed.join 1 246 naturalSix (CanalClimb.stage 0).word=horizon by
    decide +kernel] at g
  exact ⟨horizon,by decide +kernel,g⟩

theorem Two.support (h : Two x d) : (catalog 32).holds x d := by
  have f (i : Nat) (e : i≤32) : (catalog i).holds (run x (32-i)) d := by
    induction i with
    | zero => exact h.initial
    | succ i ih =>
      have u := ih (by omega)
      rw [show 32-i=32-(i+1)+1 by omega,run] at u
      exact Band.back (audit ⟨i,e⟩) u
  exact f 32 (by decide)

theorem Two.pair (h : Two x d) :
    ∃ w∈[0x72c1,0x3b2c1], Has x (d+94) 19 w := by
  obtain ⟨v,a,u⟩ := h.support
  have q : ∀ w∈(catalog 32).words, w >>> 93∈[0x72c1,0x3b2c1] := by decide +kernel
  refine ⟨v >>> 93,q v a,?_⟩
  intro i hi
  rw [Nat.testBit_shiftRight,u _ (show 93+i<112 by omega)]
  congr 1
  omega

theorem Two.common (h : Two x d) : Has x (d+94) 14 0x32c1 := by
  obtain ⟨v,a,u⟩ := h.pair
  have q : ∀ w∈[0x72c1,0x3b2c1], ∀ i : Fin 14,
      (0x32c1:Nat).testBit i.val=Nat.testBit w i.val := by decide +kernel
  exact fun i hi => (q v a ⟨i,hi⟩).trans (u _ (by omega))

theorem Two.high (h : Two x d) : x (d+106)=true := by
  have g := h.common 12 (by decide)
  rw [show d+94+↑(12:Nat)=d+106 by omega] at g
  exact g.symm.trans (by decide)

def cleared (x : Row) (d : Int) : Row := fun i => if i=d+106 then false else x i

theorem Two.send (h : Two x d) (r : Nat) :
    First (cleared x d) (d-41*↑r) (336+129*r) ∧
    Pulse (run (cleared x d) (336+129*r)) (d-41*↑r) := by
  have e : cleared x d=change x d 106 := by
    funext i
    by_cases f : i=d+106 <;> simp [cleared,change,f,h.high]
  rw [e]
  exact h.next.report r

theorem two_remain (h : CanalClimb.Installed x d n) (a : k+2≤n) :
    Two (run x (16*k)) (d+123*↑k) := by
  rw [Two,←run_add,show 16*k+32=16*(k+2) by omega,
    show d+123*↑k+246=d+123*↑(k+2:Nat) by omega]
  exact CanalClimb.through h a

end Interrupt
end Rule30.Coupler
