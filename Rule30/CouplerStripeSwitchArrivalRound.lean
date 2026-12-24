import Rule30.CouplerStripeSwitchArrivalApply

/-! Either alignment performs a fresh write at the same fixed
station and the other truth table row a bounded number of ticks later. -/
namespace Rule30.WriteChain.Switch.Arrival
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Triple (A B prior code before after)

def operand (m : Input) (d : Bool) := if d then !prior m else prior m
def action (m : Input) (d : Bool) := if d then after m else before m
def delay (d : Bool) : Nat := if d then 10 else 4

def Round (x : Row) (t : Nat) (j : Int) (m : Input) (d : Bool) :=
  Act x t j (code m) (operand m d) (action m d) (!(A m || B m)) ∧
  Act x (t+delay d) (j-↑(delay d)) (code m) (!(operand m d)) (action m (!d)) (!(A m || B m))

variable {a : Program} {m : Input} {n : Nat} {d : Bool}

theorem Leading.play (h : Leading a n m d) (r : Nat) :
    Round (sheet a) (date n d+14*r) (-321-14*↑r) m d := by
  cases d
  · constructor
    · exact h.low (k:=22+70*n+r) (by unfold date;omega)
        (by unfold date origin;rw [show phase false=0 by decide,show shift false=0 by decide];omega)
    exact h.high (k:=22+70*n+r) (by unfold date;omega)
      (by unfold date origin;rw [show phase false=0 by decide,show shift false=0 by decide,
        show delay false=4 by decide];omega)
  constructor
  · exact h.high (k:=42+70*n+r) (by unfold date;omega)
      (by unfold date origin;rw [show phase true=4 by decide,show shift true=280 by decide];omega)
  rw [show (!(operand m true))=prior m by simp [operand]]
  exact h.low (k:=43+70*n+r) (by unfold date;omega)
    (by unfold date origin;rw [show phase true=4 by decide,show shift true=280 by decide,
      show delay true=10 by decide];omega)

theorem Leading.station (h : Leading a n m d) :
    Round (sheet a) (date n d) (-321) m d := by simpa using h.play 0

theorem opposite (m : Input) (d : Bool) :
    Triple.keeps (action m d) ↔ ¬Triple.keeps (action m (!d)) := by
  cases d <;> simp [action,Triple.modes]
  cases A m <;> cases B m <;> decide

end Rule30.WriteChain.Switch.Arrival
