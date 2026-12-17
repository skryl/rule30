import Rule30.PentaTollEastStrikeGridFifoCadenceMonitor

/-! A ten-bit timing word found in the actual unmodified western
control. It is read by moving one ray east for eight ticks and back.
The proof only needs the first two 19-cell commands. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
open Two.Feedback.Control
open Routing.Op (LeftEq Pins)
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1300

def op := Dense.cmd 140453
def slice : Row := fun j => (13493684942:Nat).testBit (j+28).toNat

theorem shield : op.Safe := Dense.shielded (by decide +kernel : Dense.safe 140453=true)

theorem packed : Has slice (-28) 36 13493684942 := by
  intro i _
  rw [slice,show (-28+(i:Int)+28).toNat=i by omega]

theorem ready : op.Present slice := by
  intro i h
  change i<19 at h
  have b : ∀j : Fin 19,(140453:Nat).testBit j.val=(13493684942:Nat).testBit (9+j.val) :=
    by decide +kernel
  change (140453:Nat).testBit i=slice (-19+↑i)
  rw [slice,show (-19+(i:Int)+28).toNat=9+i by omega]
  exact b ⟨i,h⟩

theorem next (i : Nat) (h : i<9) : op.turn slice (-9+i)=(140453:Nat).testBit (10+i) := by
  have g : ∀j : Fin 9,(evolve 13493684942 13).testBit j.val=(140453:Nat).testBit (10+j.val) :=
    by decide +kernel
  have a := (packed.after 13 (m:=9) (by decide)) i h
  change run slice 13 (-9+↑i+13-19)=_
  rw [show (-9+(i:Int)+13-19)= -28+13+↑i by omega]
  exact a.symm.trans (g ⟨i,h⟩)

theorem pins {x y : Row} (h : LeftEq x (op.load (op.load y))) : Pins x 28 slice := by
  obtain ⟨p,q⟩ := Routing.Op.readied shield h
  have m := (Routing.Op.readied shield q).1
  apply Routing.Op.recover (n:=9) shield p ready
  intro j l b
  let i := (j+9).toNat
  have u : i<9 := by unfold i;omega
  have a := m (10+i) (show 10+i<19 by omega)
  change (140453:Nat).testBit (10+i)=op.turn x (-19+↑(10+i:Nat)) at a
  have t := next i u
  rw [show (-19: Int)+↑(10+i:Nat)=j by unfold i;omega] at a
  rw [show (-9:Int)+↑i=j by unfold i;omega] at t
  exact a.symm.trans t.symm

theorem leading {x y : Row} (b : LeftEq x (Cadence.load (gate 0) y)) : Pins x 28 slice := by
  let v := Toll.gate (East.flight false (path (gate 0) (finish y)))
  have a : LeftEq x (Dense.load (Station.Mode.report.list false) (Drain.card.endTape v)) := b
  let qs := (Station.Mode.report.list false).drop 2
  have p : Station.Mode.report.list false=140453::140453::qs := rfl
  rw [p,Dense.load,Dense.load] at a
  exact pins a

theorem present {x : Row} (h : initial gate x) : Has x (-28) 28 13493684942 := by
  have b := leading (h.base.trans (controller.assembled gate 0))
  intro i l
  rw [b _ (by omega) (by omega)]
  exact packed _ (by omega)

def ray (i : Nat) : Int := if 0<i ∧ i<9 then -27 else -28
def word (i : Nat) := [true,true,false,true,true,false,false,true,false,false][i]?.getD false

theorem real {x : Row} (h : initial gate x) (i : Nat) (l : i<10) :
    Ruler.frame x (i+1) (ray i)=word i := by
  have d : ∀k : Fin 10,(evolve 13493684942 (k.val+1)).testBit (ray k.val+28).toNat=word k.val :=
    by decide +kernel
  let j := (ray i+28).toNat
  have q : ray i= -27 ∨ ray i= -28 := by rw [ray];split <;> simp
  have u := ((present h).after (i+1) (m:=2) (by omega)) j (by unfold j;omega)
  rw [Ruler.frame,show ray i+↑(i+1:Nat)= -28+↑(i+1:Nat)+↑j by unfold j;omega]
  exact u.symm.trans (d ⟨i,l⟩)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
