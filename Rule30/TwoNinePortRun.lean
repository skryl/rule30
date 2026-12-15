import Rule30.TwoNinePort

/-! The fixed command tape is independent of the trits. Only the four
literal sites in the finite input depend on the initial registers. -/
namespace Rule30.Two.Feedback.Nine.Port
open Recurrent Control Packet Plan.Packed Routing.Op
set_option Elab.async false


open Device (Stream)

def input (p : Stream) (x y : Trit) : Row := fun i =>
  if i<0 then Dense.load loader (p.tape 0) i
  else if i<13 then (payload x y).testBit i.toNat else false

theorem pins (p : Stream) (x y : Trit) :
    Has (input p x y) 0 35 (payload x y) := by
  have r (j : Fin 35) (u v : Trit) : (payload u v).testBit j.val=
      if (j.val:Int)<13 then (payload u v).testBit j.val else false := by
    decide +revert +kernel
  intro i l
  rw [input,Int.zero_add,if_neg (by omega),show (i:Int).toNat=i by omega]
  exact r ⟨i,l⟩ _ _

theorem literal (p : Stream) (x y : Trit) :
    (input p x y 2=decide (x=1)) ∧ (input p x y 5=decide (x=2)) ∧
    (input p x y 7=decide (y=1)) ∧ (input p x y 4=decide (y=2)) := by
  change (payload x y).testBit 2=_ ∧ (payload x y).testBit 5=_ ∧
      (payload x y).testBit 7=_ ∧ (payload x y).testBit 4=_
  decide +revert +kernel

theorem common (p : Stream) (x y u v : Trit) (i : Int)
    (a : i≠2) (b : i≠5) (c : i≠7) (d : i≠4) : input p x y i=input p u v i := by
  have e (w z : Trit) (j : Fin 13) (a : j.val≠2) (b : j.val≠5) (c : j.val≠7)
      (d : j.val≠4) : (payload w z).testBit j.val=(4936:Nat).testBit j.val := by
    decide +revert +kernel
  simp only [input]
  split
  · rfl
  split
  · let j : Fin 13 := ⟨i.toNat,by omega⟩
    have r (w z : Trit) := e w z j (by dsimp [j];omega) (by dsimp [j];omega)
      (by dsimp [j];omega) (by dsimp [j];omega)
    exact (r x y).trans (r u v).symm
  rfl

def clock (p : Stream) (i : Nat) := 3+p.clock i

theorem execute (p : Stream) (x y : Trit) (i : Nat) :
    p.Ready i (frame (input p x y) (clock p i)) (p.state (state x y) i) := by
  induction i with
  | zero =>
    rw [clock,Device.Stream.clock,Device.Stream.state,Nat.add_zero]
    exact enter (fun i l => if_pos l) (pins p x y)
  | succ i ih =>
    rw [clock,Device.Stream.clock,←Nat.add_assoc,frame_add,Device.Stream.state]
    exact ih.next

theorem observe (p : Stream) (x y : Trit) (i : Nat) :
    Nine.read (fun j => run (input p x y) (13*clock p i) (j-6*clock p i))=
      p.state (state x y) i := (execute p x y i).readout

end Rule30.Two.Feedback.Nine.Port
