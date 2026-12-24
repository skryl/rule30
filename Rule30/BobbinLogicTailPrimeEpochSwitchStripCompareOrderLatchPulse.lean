import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatch

/-! Follow any certified prefix through the ordinary five-tick motion. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
open Carrier (Agree ray)
open Commands (Op)

def stroke : List Op :=
  [(false,false),(false,true),(false,true),(true,true),(false,false)]

def pass (w : List Bool) := (stroke.foldl update w).drop 2

def follow (w : List Bool) : Nat → List Bool
  | 0 => w
  | n+1 => pass (follow w n)

private theorem reading {x : Row} {u : Op} {a : List Bool} (h : Agree 0 x terminal)
    (n : Nat) (r : head (ray terminal n)=u) (g : covers (ray x n) 1 a) :
    covers (ray x (n+1)) 1 (update a u) := by
  rw [Carrier.add]
  apply tick _ g
  rw [head,h.after n _ (by decide),h.after n _ (by decide)]
  exact r

theorem pulse {x : Row} {q : Bool} {w : List Bool}
    (h : valid x [] q) (g : covers x 1 w) : covers (Wake.view x 1) 1 (pass w) := by
  have f : Agree 0 x terminal := h.1
  have a : covers (ray x 0) 1 w := by
    rw [show ray x 0=x by funext j;simp [ray,Rule30.run]]
    exact g
  have b := reading (u:=(false,false)) f 0 rfl a
  have c := reading (u:=(false,true)) f 1 rfl b
  have d := reading (u:=(false,true)) f 2 rfl c
  have e := reading (u:=(true,true)) f 3 rfl d
  have z := reading (u:=(false,false)) f 4 rfl e
  exact drop z

theorem again {x : Row} {q : Bool} {w : List Bool}
    (h : valid x [] q) (g : covers x 1 w) (n : Nat) :
    covers (Wake.view x n) 1 (follow w n) := by
  induction n with
  | zero => rw [Wake.zero];exact g
  | succ n ih =>
    rw [←Wake.plus]
    exact pulse (endless h n) ih

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
