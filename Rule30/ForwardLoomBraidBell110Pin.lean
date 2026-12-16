import Rule30.ForwardLoomBraidBell110Alarm

/-! An edit at the ninth site controls the six-tick word at
receiver offset 3. The first five samples stay low, and the last
sample is the complement of the actual physical enable. -/
namespace Rule30.ForwardLoom.Braid.Bell110
open Pulse110 (Phase)
open Packet (Has evolve)
open Plan.Packed (join)
open Routing.Op (LeftEq readied)

def hold (x : Row) := ∀i : Fin 6,run x i.val 3=false
def short (d : Bool) (i : Nat) :=
  (evolve (join 1 31 receive.bits (pin .low d)) i).testBit (34-i)

theorem pattern : ∀d : Bool,∀i : Fin 6,short d i.val=((!d) && decide (i.val=5)) := by
  decide +kernel

theorem vertical {x y : Row} (l : LeftEq x (receive.load y)) (h : Ready x .low) :
    hold x ↔ x 8=true := by
  have cmd : Has x (-31) 31 receive.bits := (readied safeReceive l).1
  have z (i : Fin 6) : run x i.val 3=((!(x 8)) && decide (i.val=5)) := by
    have u := (cmd.append (ninth h)).after i.val (m:=40-2*i.val) (by omega)
    have r := u (34-i.val) (by omega)
    rw [show (-31:Int)+↑i.val+↑(34-i.val)=3 by omega] at r
    exact r.symm.trans (pattern (x 8) i)
  constructor
  · intro a
    have g := a ⟨5,by decide⟩
    rw [z] at g
    simpa using g
  intro g i
  simp [z,g]

theorem live {x y : Row} (l : LeftEq x (receive.load y)) (h : Ready x .low) (d : Bool) :
    hold (edit x 8 d) ↔ d=true := by
  have p : LeftEq (edit x 8 d) (receive.load y) := by
    intro i g
    rw [edit,if_neg (by omega)]
    exact l i g
  have a : Ready (edit x 8 d) .low := by
    intro i g
    rw [edit,if_neg (by omega)]
    exact h i g
  rw [vertical p a,show edit x 8 d 8=d by simp [edit]]

end Rule30.ForwardLoom.Braid.Bell110
