import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryScan

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
A six-cell stationary word is impossible on a charged pass and first appears
at tick 220 on an exhausted pass, for either marker.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

def twice := bits+(bits <<< 240)
def Event (x : Tape) (n t : Nat) := Face (steps x t) (n+80+t)

theorem window (h : drop x n=stock) : Window x n 480 twice.testBit := by
  have p : ∀i : Fin 480,stock i.val=twice.testBit i.val := by decide +kernel
  exact fun j hj => (congrFun h j).trans (p ⟨j,hj⟩)

theorem shifted (h : drop x n=stock) :
    Window x (n+14) 466 (twice >>> 14).testBit := by
  intro j l
  rw [Nat.testBit_shiftRight,Nat.add_assoc]
  exact window h _ (by omega)

theorem quiet (h : AtPlate x n i b) (l : 6≤i) (r : t<240) : ¬ Event x n t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have a := h.live.pulses.split.1.future
  have f := (Horizon.exact_word _).mpr a
  have g : scan 480 twice 72 (Horizon.encode (stack 6).reverse) 80 false 240=true := by
    decide +kernel
  have e := checked (window h.field) f g r
  exact fun m => Bool.noConfusion (e.mp m).1

private theorem early (hn : 2≤n) (h : AtPlate x n 0 b) (l : t<168) : ¬Event x n t := by
  cases b
  · have a : Mark x (n+14) (mid false) := (write hn h.live (h.field.trans reload)).2.1
    have f := (Horizon.exact_word _).mpr a.future
    have g : scan 466 (twice >>> 14) 16 (Horizon.encode (mid false)) 66 false 168=true := by
      decide +kernel
    have e := checked (shifted h.field) f g l
    rw [show n+14+66=n+80 by omega] at e
    exact fun m => Bool.noConfusion (e.mp m).1
  · have a : Mark x n (pattern 3) := h.live.marker
    have f := (Horizon.exact_word _).mpr a.future
    have g : scan 480 twice 12 (Horizon.encode (pattern 3)) 80 false 168=true := by
      decide +kernel
    have e := checked (window h.field) f g l
    exact fun m => Bool.noConfusion (e.mp m).1

private theorem endChecks : ∀b : Bool,scan 480 twice (prolonged b).length
    (Horizon.encode (prolonged b)) 8 true 53=true := by decide +kernel

theorem exhausted (hn : 2≤n) (h : AtPlate x n 0 b) (l : t≤220) :
    Event x n t ↔ t=220 := by
  by_cases r : t<168
  · exact iff_of_false (early hn h r) (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt r)
  have p := spin hn h
  have e : Mark (steps x 168) (n+240) (prolonged b) :=
    (Weight.cross (reach b) hn h.live (h.field.trans reload)).2
  have f := (Horizon.exact_word _).mpr e.future
  have z := checked (window p.field) f (endChecks b) (show k<53 by omega)
  rw [Event,steps_add,show n+80+(168+k)=n+240+8+k by omega,z]
  simp only [true_and]
  omega

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
