import Rule30.CouplerStripeSwitchArrivalPosition
import Rule30.CouplerStripeSwitchTripleResult

/-! The same earliest packet selects the first seven-tick
disagreement, with no assumption on the later slots. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Triple (port field)
open Tower (Live)

def mark (n : Nat) (m : Input) (d : Bool) := ↑(origin n d)+port m

variable {a : Program} {m : Input} {n : Nat} {d : Bool}

theorem Leading.breakAt (h : Leading a n m d) (t : Nat) (l : 294≤t) :
    Break (sheet a) (mark n m d) t := by
  have g := Triple.first m (phase d+t) (by omega)
  have v := (Triple.range m).2
  constructor
  · intro j w
    let i := j-↑(origin n d)
    have e : i≤port m-1 := by unfold mark at w;unfold i;omega
    rw [show j=↑(origin n d)+i by unfold i;omega,h.raw _ _ (by omega),h.raw _ _ (by omega),
      ←Nat.add_assoc (phase d)]
    exact g.1 i e
  rw [mark,h.raw _ _ v,h.raw _ _ v,←Nat.add_assoc (phase d)]
  exact g.2

theorem Leading.live (h : Leading a n m d) :
    Live (sheet a) (mark n m d) := by
  have b := Triple.range m
  exact ⟨Tower.active (fun t l => h.breakAt t (by omega)),by unfold mark;omega,
    fun i l => h.vacant i (by omega)⟩

theorem Leading.center (h : Leading a n m d) (i : Int) (p : i≤388) (t u : Nat) :
    ray (field m) (phase d+t+u) i=ray (sheet a) (t+u) (↑(origin n d)+i) := by
  rw [h.raw _ _ p,Nat.add_assoc]

end Rule30.WriteChain.Switch.Arrival
