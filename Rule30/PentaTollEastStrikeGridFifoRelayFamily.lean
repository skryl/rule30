import Rule30.PentaTollEastStrikeGridFifoRelayControl

/-! One encoding for a fixed firmware, including both initial state
bits and all finite eastern words. The western period, cut, and the
whole west are independent of the length of the eastern patch. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Relay
open Block (Bit packet)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

def mounted (p : Program) (v : List Bool) :=
  controller.row (plan p) (packet none v.head?) v.tail

def family (p : Program) (n r : Nat) : Encoding :=
  Append.base (controller.row (plan p) (packet none none) [])
    (524288*(3*n+3*r)) (1048576*(3*n+3*r)) (mounted p)

variable {p : Program} {n r : Nat}

theorem allRows (h : Controller.Repeats p n r) (u : List Bool) :
    (family p n r).row u=mounted p u := by
  have v : controller.Returns (plan p) (packet none none) :=
    fun k => (runs (p:=p) (b:=none) (controller.seed (plan p) (packet none none) []) k).base
  have d := controller.determined (repeats h) v
  rw [family,Append.baseRow]
  apply d.encoded (m:=8+u.tail.length) (f:=mounted p) u
  · intro j l
    rw [mounted,Controller.row,Controller.row,if_pos l,if_pos l]
  intro j l
  rw [mounted,Controller.row,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem realized (h : Controller.Repeats p n r) (b : Bool) (u : List Bool) :
    (family p n r).row (b::u)=(install p n r (some b)).row u := by
  rw [allRows h,mounted,built h]
  rfl

theorem west (h : Controller.Repeats p n r) (u v : List Bool) (j : Int) (l : j<0) :
    (family p n r).row u j=(family p n r).row v j := by
  rw [allRows h,allRows h,mounted,mounted,Controller.row,Controller.row,if_pos l,if_pos l]

theorem literal (h : Controller.Repeats p n r) (b : Bool) (u : List Bool) (j : Int) (l : 8≤j) :
    (family p n r).row (b::u) j=u[(j-8).toNat]?.getD false := by
  rw [realized h,east h _ _ _ l]

theorem blank (h : Controller.Repeats p n r) (b : Bool) (u : List Bool) :
    ∀j,7+(u.length:Int)<j → (family p n r).row (b::u) j=false := by
  intro j l
  rw [literal h _ _ _ (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem oneBit (h : Controller.Repeats p n r) (u : List Bool) (j : Int) :
    (family p n r).row (false::u) j≠(family p n r).row (true::u) j ↔ j=7 := by
  rw [realized h,realized h]
  exact difference h _ _

def firmware (f : Dual.Logic) := family (loop f) 0 1

theorem feedbackRow (f : Dual.Logic) (a : Bool) (u : List Bool) (j : Nat) :
    let x := (firmware f).row (a::u)
    let y := run x (524288*(3*j))
    let z := run x (524288*(3*(j+1)))
    y 5=true ∧ z 7=Dual.accept f (y 7) (pickup x (3*j+(y 7).toNat)) := by
  rw [firmware,realized (periodic f)]
  exact chain f a u j

theorem noAlarm (f : Dual.Logic) (v : List Bool) (a : Bool) (t : Nat) :
    ¬Plate.alarm.fires (run ((firmware f).row (a::v)) t) := by
  rw [firmware,realized (periodic f)]
  exact quiet _ _ _ _

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Relay
