import Rule30.TwoNineSwitch

/-! A single 13-tick command separates any subset of labels 0, 1 and 2,
with a common decision on the other six labels. Both decisions leave
the same lower tape and an adjacent high guard. -/
namespace Rule30.Two.Feedback.Nine.Sense
open Recurrent Control Packet Plan.Packed Routing.Op
set_option Elab.async false

abbrev Tip := Fin 16

def code (p : Tip) :=
  [2699,10817,6786,163080,9294,2690,53290,10112,
   10113,53291,2691,9295,163081,6787,10816,2698][p.val]!

def accepts (p : Tip) (s : State) := p.val.testBit (min s.val 3)
def load (p : Tip) (y : Row) := (Dense.cmd (code p)).load y

structure Output (x y : Row) (b : Bool) : Prop where
  lower : LeftEq x y
  flag : x 0=(!b)
  high : x 1=true

set_option maxHeartbeats 7000000 in
theorem safe (p : Tip) : Dense.safe (code p)=true := by decide +revert +kernel

private theorem checked (p : Tip) (s : State) :
    let a := evolve (join 1 19 (code p) (packet s)) 13
    a.testBit 0=(!accepts p s) ∧ a.testBit 1=true := by decide +revert +kernel

theorem read {x y : Row} {p : Tip} {s : State} (h : Held x (load p y) s) :
    Output (frame x 1) y (accepts p s) := by
  obtain ⟨v,d⟩ := readied (Dense.shielded (safe p)) h.base
  have u : Has x (-19) 19 (code p) := v
  have a := (u.append h.data).after (m:=2) 13 (by have := width_ge s;omega)
  constructor
  · intro j l
    have w := d j l
    change run x 13 (j+13-19)=_ at w
    rw [show j+13-19=j-6 by omega] at w
    exact w
  · exact (a 0 (by decide)).symm.trans (checked p s).1
  exact (a 1 (by decide)).symm.trans (checked p s).2

end Rule30.Two.Feedback.Nine.Sense
