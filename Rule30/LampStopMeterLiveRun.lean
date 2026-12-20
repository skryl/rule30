import Rule30.LampStopMeterLivePixel

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 15000

/-!
Carry-dependent timing on a one-sided tape. Only the diagnostic
branch is altered. Its output still supports a completely independent
continuation of passive jobs, with no repair of any operand.
-/
namespace Field.Machine.Finite.Beacon.Charge
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x s : Tape} {n i m : Nat} {b c z : Bool} {w : List Bool}

def base (i : Nat) := 12*(i+3)
def moment (i : Nat) := base i+7
def changed (x : Tape) (n i : Nat) :=
  RingScan.replace (steps x (moment i)) (n+53) (!(steps x (moment i) (n+53)))
def branch (x : Tape) (n i : Nat) (c : Bool) :=
  shadow (steps x (base i)) (n+48) c

theorem transit (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=prefixTape (word b) s) (v : Stable s) :
    steps x (moment i) (n+53)=(c && b) ∧
    steps (branch x n i c) 7=changed x n i ∧
    Running (branch x n i c) (n+172) (6+(c && !b).toNat) c ∧
    drop (branch x n i c) (n+172)=s := by
  rw [word,pack] at d
  have p := h.pulses.stock d (prepend _ (prepend _ v))
  obtain ⟨⟨a,g⟩,_⟩ := enter b c hn h.mark p (prepend _ v)
  rw [(sizes b).1,←steps_add,←Nat.mul_add] at a g
  obtain ⟨e,t⟩ := pixel (by omega) a g
  rw [moment,steps_add]
  refine ⟨e,?_,altered (by omega) a,?_⟩
  · rw [changed,moment,steps_add,base,show n+53=n+48+5 by omega,e]
    exact t
  · exact (alternate _ _ _).2.trans (endStock g)

theorem onward (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=prefixTape (word b++w) Ripple.tail)
    (r : Works (register c) (register z) w m) :
    let j := n+172+width w
    steps x (moment i) (n+53)=(c && b) ∧
    steps (branch x n i c) 7=changed x n i ∧
    Distance x j (i+toll b c+m) ∧ drop x j=Ripple.tail ∧
    State (branch x n i c) j (6+(c && !b).toNat+m) z := by
  rw [pack] at d
  have v := prepend w Ripple.stable
  obtain ⟨pin,p,q,t⟩ := transit hn h d v
  have a := transfer (action b c) hn h d v
  have l := endStock d
  rw [(sizes b).2.2] at a l
  have f := transfer r (by omega) a l Ripple.stable
  have g := transfer r (by omega) q t Ripple.stable
  exact ⟨pin,p,f.pulses,endStock l,g.pulses,truncate g.mark (short _),endStock t⟩

end Field.Machine.Finite.Beacon.Charge
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
