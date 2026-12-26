import Rule30.BobbinLogicTailPrimeRotorCapClock

/-! One additional cell beside the first physical report. Extending
the stock one place beyond the original outer boundary gives a low
there at the report time on both outcomes. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor.Bell
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter Horizon

set_option Elab.async false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 22000

variable {x : Tape} {n q : Nat}

theorem rimCode : ∀r : Fin 4,
    (roll 1092 (bits 78) signal (300+36*r.val)).testBit (469+56*r.val)=false := by
  decide +kernel

theorem rimAt (h : Ready x n) (r : Fin 4) :
    steps x (300+36*r.val) (n+(469+56*r.val))=false := by
  have g := h.seen
  rw [show 1506=(300+36*r.val)+(1506-(300+36*r.val)) by omega] at g
  have w := rolled (by decide : 2≤1092) (windows h).2 (Horizon.Seen.split g).1
  exact (w _ (show 469+56*r.val<1092 by omega)).trans (rimCode r)

theorem rim (h : Waiting x n (5*q)) (p : Nat) :
    steps x (1308+168*q+144*p) (n+2037+168*q+224*p)=false := by
  let j := 7+3*q/4+p
  let r : Fin 4 := ⟨3*q%4,by omega⟩
  have e : 4*j+r.val=28+3*q+4*p := by unfold j r;simp only;omega
  have g := rimAt (h.laps j).ready r
  rw [←steps_add,show 12*(5*q+12*j)+(300+36*r.val)=1308+168*q+144*p by omega,
    show n+224*j+(469+56*r.val)=n+2037+168*q+224*p by omega] at g
  exact g


def wide (v : List Bool) := Terminal.board (Program.seed v) (Program.wall v.length) (Program.cap v.length+1) 2

theorem low (v : List Bool) : Rule30.run (wide v) (Program.clock v) (-10985)=false := by
  obtain ⟨h,d⟩ := Program.ready v
  have z := rim (feed (by unfold Program.wall;omega) h d) 316
  rw [←steps_add] at z
  have a := Program.included v
  rw [wide,Terminal.tap (j:=Program.wall v.length+27524+2037+168*Program.rank v+224*316) _ _ _ _ _ _
    (by unfold Terminal.extent;omega) (by unfold Program.clock Terminal.date Terminal.origin;omega),
    show 2+Program.clock v=17268+(1308+168*Program.rank v+144*316) by unfold Program.clock Terminal.date;omega]
  exact z

theorem blank (v : List Bool) :
    wide v (↑(Program.anchor v.length)-↑(Program.size v.length))=false := by
  obtain ⟨_,d⟩ := Program.ready v
  have h : drop (Program.seed v) (Program.wall v.length+18844)=stock := by
    rw [Rec.split,d,Rule30.Selector.Weighted.Receiver.tail]
  have e := Cap.early h (j:=81501+168*Program.cap v.length) (t:=2) (by omega)
  rw [show Program.wall v.length+18844+(81501+168*Program.cap v.length)=Program.size v.length by
    unfold Program.size Terminal.extent;omega,Cap.level,
    show (81501+168*Program.cap v.length)%14=7 by omega] at e
  rw [wide,Terminal.board,show Terminal.origin (Program.wall v.length) 2=Program.anchor v.length by rfl,
    RingScan.row,if_neg (by omega),show (-((↑(Program.anchor v.length):Int)-↑(Program.size v.length)-
      ↑(Program.anchor v.length))).toNat=Program.size v.length by omega,Terminal.clip,
      if_pos (by unfold Program.size Terminal.extent;omega),e]
  rfl

end Field.Pair.Prime.Rotor.Bell
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
