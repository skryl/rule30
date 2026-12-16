import Rule30.PentaSplicePeriod

namespace Rule30.Penta.Splice
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {b c d e p : Bool}

variable {z : Tape} {n r : Nat}

theorem Tape.repeats.all (h : z.repeats n r) (f : List Bool → Bool) (w : List Bool)
    (i : Nat) :
    let x := (z.compile n r f).row w
    let s := z.stateAt (f w) i
    run x (65*i) (7-27*↑i)=s ∧
    run x (65*i) (-1-27*↑i)=(z.code i).2 ∧
    run x (65*i+13) (-4-27*↑i)=((z.code i).2 || s) ∧
    run x (65*i+13) (-17-27*↑i)=(z.code i).1 ∧
    run x (65*i+65) (-20-27*↑i)=z.stateAt (f w) (i+1) := by
  rw [h.built]
  let u := (z.runAt (f w) i).read
  obtain ⟨a,b,c,_⟩ := causal u
  rw [position] at a b c
  exact ⟨(Splice.pins u).2,(Splice.pins u).1,a,b,c⟩

def Tape.test (z : Tape) (d c : Bool) (i : Nat) : Row := fun j =>
  if j= -4-27*↑i then c else run (z.begin d) (65*i+13) j

theorem Tape.changed (z : Tape) (d c : Bool) (i : Nat) :
    z.live (fun j => run (z.test d c i) 52 (j-27*↑(i+1:Nat)))
      (i+1) (result (z.code i).1 c) := by
  have t := (z.runAt d i).fork c
  have e : edit (walk (z.begin d) i) c=(fun j => z.test d c i (j-27*↑i)) := by
    funext j
    rw [edit,test,position]
    split <;> rename_i h <;> first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
  rw [e] at t
  simp only [Recurrent.translate] at t
  rw [show (fun j => run (z.test d c i) 52 (j-27*↑(i+1:Nat)))=
      (fun j => run (z.test d c i) 52 (j-27-27*↑i)) by funext j;congr 1;omega]
  exact t

end Rule30.Penta.Splice
