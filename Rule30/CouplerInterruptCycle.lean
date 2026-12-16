import Rule30.CouplerInterruptPulse

/-! Every repair cycle other than the terminal state has these same
two interrupt sites. Mid-run comparisons are diagnostic copies. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt

variable {x : Row} {d : Int} {n k : Nat}

theorem Continuation.profile (h : Continuation x d) :
    ∃ w∈[0x1fd69c1,0x39072c1,0x84bb2c1,0xefd69c1], Has x (d+94) 28 w := by
  obtain ⟨w,v,e⟩ := h.support
  have a : ∀ z∈(layer 16).words,
      z >>> 93 ∈ [0x1fd69c1,0x39072c1,0x84bb2c1,0xefd69c1] := by decide +kernel
  refine ⟨w >>> 93,a w v,?_⟩
  intro i hi
  rw [Nat.testBit_shiftRight,e _ (show 93+i<121 by omega)]
  congr 1
  omega

theorem Continuation.controls (h : Continuation x d) :
    Has x (d+94) 8 0xc1 ∧ x (d+95)=false ∧
      x (d+106)=(!x (d+102)) := by
  have a : ∀ z∈[0x1fd69c1,0x39072c1,0x84bb2c1,0xefd69c1],
      (∀ i : Fin 8, (0xc1:Nat).testBit i.val=Nat.testBit z i.val) ∧
        z.testBit 1=false ∧ z.testBit 12=(!z.testBit 8) := by decide +kernel
  obtain ⟨w,v,e⟩ := h.profile
  obtain ⟨s,t,u⟩ := a w v
  refine ⟨fun i hi => (s ⟨i,hi⟩).trans (e _ (by omega)),?_,?_⟩
  · rw [e 1 (by decide),show d+94+↑(1:Nat)=d+95 by omega] at t
    exact t
  rw [e 12 (by decide),e 8 (by decide),show d+94+↑(12:Nat)=d+106 by omega,
    show d+94+↑(8:Nat)=d+102 by omega] at u
  exact u

theorem continuing (h : CanalClimb.Installed x d n) (a : k<n) :
    Continuation (run x (16*k)) (d+123*↑k) := by
  rw [Continuation,←run_add,show 16*k+16=16*(k+1) by omega,
    show d+123*↑k+123=d+123*↑(k+1:Nat) by omega]
  exact CanalClimb.through h (by omega)

def copy (x : Row) (d : Int) (k j : Nat) :=
  change (run x (16*k)) (d+123*↑k) j

theorem send_cycle (h : CanalClimb.Installed x d n) (a : k<n) :
    (∀ t<16*k, ¬hit (run x t) d) ∧
    First (copy x d k 106) d (336+387*k) ∧
    Pulse (run (copy x d k 106) (336+387*k)) d := by
  refine ⟨fun t e => by simpa using h.dark 0 t (by omega),?_⟩
  have q := (continuing h a).report (3*k)
  rw [show d+123*↑k-41*↑(3*k:Nat)=d by omega,show 129*(3*k)=387*k by omega] at q
  exact q

theorem stop_cycle (h : CanalClimb.Installed x d n) (a : k<n) :
    (∀ t<16*k, ¬hit (run x t) d) ∧ Off (copy x d k 95) d := by
  refine ⟨fun t e => by simpa using h.dark 0 t (by omega),?_⟩
  intro j t
  have r := (continuing h a).stop.1 (3*k+j) t
  rwa [show d+123*↑k-41*↑(3*k+j:Nat)=d-41*↑j by omega] at r

end Interrupt
end Rule30.Coupler
