import Rule30.CouplerStripeSwitchArrivalProgram

/-! Translation by 280 rays advances the western phase by four.
Consequently each alignment has exactly the same exterior. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 3000000
open Carrier (ray Agree)
open Triple (field)

theorem templateShift (i : Fin 980) :
    base.testBit ((i.val+700)%980)=bit (column table i.val) 4 := by
  decide +revert +kernel

theorem exterior (n : Nat) (d : Bool) (i : Int) :
    background (↑(origin n d)+i)=ray background (phase d) i := by
  cases d
  · rw [show phase false=0 by decide,ray,Rule30.run,Int.natCast_zero,Int.sub_zero]
    exact sameBase _ _ (by unfold origin;rw [show shift false=0 by decide];omega)
  rw [evolves,background,template,show phase true=4 by decide,
    show address (↑(origin n true)+i)=(address i+700)%980 by
      unfold address origin;rw [show shift true=280 by decide];omega]
  exact templateShift ⟨address i,by unfold address;omega⟩

def locate (x : Row) (n : Nat) (d : Bool) (i : Int) := x (↑(origin n d)+i)

theorem travel (x : Row) (n : Nat) (d : Bool) (t : Nat) (i : Int) :
    ray (locate x n d) t i=ray x t (↑(origin n d)+i) := by
  induction t generalizing i with
  | zero => simp [ray,Rule30.run,locate]
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance x,ih,ih,ih,
      show ↑(origin n d)+(i-2)=↑(origin n d)+i-2 by omega,
      show ↑(origin n d)+(i-1)=↑(origin n d)+i-1 by omega]

variable {a : Program} {n : Nat} {m : Input} {d : Bool}

theorem Leading.focused (h : Leading a n m d) :
    Agree 388 (locate (sheet a) n d) (ray (field m) (phase d)) := by
  intro i u
  unfold locate
  by_cases e : 140≤i
  · exact write h.here i e u
  rw [h.vacant _ (by omega),exterior,(Triple.given m).after _ i (by omega)]

theorem Leading.raw (h : Leading a n m d) (t : Nat) (i : Int) (u : i≤388) :
    ray (sheet a) t (↑(origin n d)+i)=ray (field m) (phase d+t) i := by
  rw [←travel,Carrier.add,h.focused.after t i u]

theorem Leading.trace (h : Leading a n m d) (t : Nat) (i : Int) (u : i≤388) :
    Rule30.run (sheet a) t (↑(origin n d)+i-↑t)=ray (field m) (phase d+t) i :=
  h.raw t i u

end Rule30.WriteChain.Switch.Arrival
