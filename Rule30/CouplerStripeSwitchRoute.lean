import Rule30.CouplerStripeSwitchDecision
import Rule30.CouplerStripeSwitchLoad

/-! The result survives at the first selected gate and drives
a second physical address. Its two gap choices depend on both
the first selection and the computed bit. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def message (m : Input) :=
  if m.near then
    if m.answer then 67 else 60
  else
    if m.answer then 124 else 3

def control (m : Input) :=
  if m.near then
    if m.answer then 19 else 3
  else
    if m.answer then 82 else 120

theorem link (m : Input) :
    Rule (supply m) 0 (message m) ∧ message m<128 ∧
      bit (message m) 350=m.stored := by
  unfold message supply Input.stored
  cases m.near <;> cases m.answer <;> decide

variable {m : Input} {x : Row}

theorem held (h : m.Ready x) :
    Station x (↑m.gate) 350 (message m) :=
  ⟨(first h).low,renew (first h).source (first h).low (link m).1 (link m).2.1
    ((loads h).trans (link m).2.2.symm)⟩

theorem addressed (h : m.Ready x) :
    First x (↑m.gate) (↑m.output) 1900 (control m) := by
  have a := held h
  unfold Input.gate Input.output message control at *
  cases e : m.near <;> cases d : m.answer <;>
    simp only [e,d,Bool.false_eq_true,↓reduceIte] at a ⊢
  · exact (valid3.first a).wait (by decide)
  · exact (valid124.first a).wait (by decide)
  · exact (valid60.first a).wait (by decide)
  exact (valid67.first a).wait (by decide)

theorem erased (h : m.Ready x) (e : m.near=false) : Wave x 16 350 79 := by
  have a := armed h
  rw [launch,e] at a
  have v := (valid8.each a 16 (by decide)).2
  exact v.wait (by decide)

theorem retained (h : m.Ready x) (e : m.near=true) (t : Nat) :
    ray x (350+7*t) 16=m.answer := by
  have v := (held h).2 (350+7*t) (by omega)
  rw [Input.gate,e] at v
  have f : bit (message m) (350+7*t)=bit (message m) 350 := by
    rw [bit,bit,show (350+7*t)%7=350%7 by omega]
  rw [f,(link m).2.2,Input.stored,e] at v
  exact v

end Rule30.WriteChain.Switch
