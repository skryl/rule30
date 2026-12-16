import Rule30.DrumPitchLogicIntakeALUOrbit

/-! The six-slot instruction on raw rows. At every slot, even
inside a computation, the stop-card lamp and phase equations hold.
At any first data lamp a single-site edit substitutes the operand
for the current update and feeds the result to the entire suffix. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem one {x : Row} {j : Nat} {u : Data} (h : Delay.Display (Relay.scene x j) u)
    (e : Relay.phaseAt x (j+1)=xor (rear u) (front u)) : Relay.Observed x j := by
  obtain ⟨v,w,z,t⟩ := h
  refine ⟨?_,z,?_⟩
  · rw [e,Relay.input,Relay.phaseAt,v,w]
  intro k l
  have eq : ∀u,∀m : Fin 9,Radix.output Delay.card u m.val=((m.val==8) && front u) ∧
      Radix.flag Delay.card u m.val=((m.val==0) && front u && !rear u) := by decide
  have r := eq u ⟨k,l⟩
  rw [Relay.input,Relay.phaseAt,v,w]
  exact ⟨(t k l).1.trans r.1,(t k l).2.trans r.2⟩

private theorem two {x : Row} {j : Nat} {u : Data} {g : Gate} (h : Shows x j u)
    (r : Shows x (j+2) (move g u)) : Relay.Observed x j ∧ Relay.Observed x (j+1) := by
  obtain ⟨_,w,z,t⟩ := values g u
  refine ⟨one h.2.1 (h.2.2.2.1.trans (t.trans w)),one h.2.2 ?_⟩
  rw [z,Bool.xor_false,t]
  exact r.1.2.1

variable (p : Program) (a c : Bool) (tail : Row)

theorem observed (i : Nat) : Relay.Observed (row p a c tail) i := by
  let j := i/6
  obtain ⟨s,t,u⟩ := display p a c tail j
  have z := (display p a c tail (j+1)).1
  rw [register,Logic.state,Nat.mul_succ,←compiled (p j) (Logic.state p (mk c a) j)] at z
  have l := two (g:=part (p j) 0) s t
  have m := two (g:=part (p j) 1) t u
  have n := two (g:=part (p j) 2) u z
  have r : 6*j≤i ∧ i<6*j+6 := by unfold j;omega
  rcases (show i=6*j ∨ i=6*j+1 ∨ i=6*j+2 ∨ i=6*j+3 ∨ i=6*j+4 ∨ i=6*j+5 by omega) with
    e|e|e|e|e|e
  · rw [e];exact l.1
  · rw [e];exact l.2
  · rw [e];exact m.1
  · rw [e];exact m.2
  · rw [e];exact n.1
  · rw [e];exact n.2

def edited (p : Program) (j : Nat) (u : Data) (v : Bool) (n : Nat) :=
  next p (j+1) (p j (Delay.patch u v)) n

/-- The three physical register cells and the retransmitted data
lamp after n further updates. The relative time starts on the
source lamp row. -/
def Effect (y : Row) (j n : Nat) (w : Data) :=
  let i := j+1+n
  run y (10678+12636*n) (-2161-5832*(i:Int))=front w ∧
  run y (10678+12636*n) (-2158-5832*(i:Int))=rear w ∧
  run y (10678+12636*n) (-2156-5832*(i:Int))=status w ∧
  run y (12636*(n+1)) (-3061-5832*(i:Int))=front w

private theorem shiftedEdit (x : Row) (j : Nat) (v : Bool) :
    EdgeTrain.put (run (Penta.Tern.frame (Relay.scene x (6*j)) 50) 8) (-1) v=
      DrumMirror.Rail.shift (Relay.edit x (6*j) v) (18*↑(170+324*j:Nat)) := by
  funext i
  rw [Relay.scene,←compose,show 120+54*(6*j)+50=170+324*j by omega]
  unfold Penta.Tern.frame
  rw [Relay.edit,DrumMirror.Rail.shift,EdgeTrain.put,EdgeTrain.put,
    Recurrent.translate,←run_add,←run_add]
  split <;> split <;> first | rfl | omega | exact East.sameSite (by omega) (by omega)

private def target (x : Row) (j n : Nat) (v : Bool) :=
  film (stepBy (Return.assign (Penta.Tern.frame (Relay.scene x (6*j)) 50) v) (273+324*n))

private theorem position (x : Row) (j n : Nat) (v : Bool) (m : Int) :
    target x j n v m=
    run (Relay.edit x (6*j) v) (10678+12636*n) (m-18*↑(120+324*(j+1+n):Nat)) := by
  rw [target,film,DrumMirror.Rail.shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

private theorem lamp (x : Row) (j n : Nat) (v : Bool) :
    Penta.Tern.lamp (target x j n v) 50=
    run (Relay.edit x (6*j) v) (12636*(n+1)) (-3061-5832*↑(j+1+n:Nat)) := by
  rw [Penta.Tern.lamp,target,film,shifted,←run_add,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

theorem transfer (j : Nat) (v : Bool) (n : Nat) :
    Effect (Relay.edit (row p a c tail) (6*j) v) j n (edited p j (register p a c j) v n) := by
  have z := ((stored p a c tail j).write v).2.later n
  rw [←stepBy_add,Delay.revised,panel] at z
  let x := row p a c tail
  let w := edited p j (register p a c j) v n
  have h : Pins (target x j n v) w := z.trace.1.1
  have e : Penta.Tern.lamp (target x j n v) 50=front w := (z.write true).1
  rw [Pins,position,position,position] at h
  rw [lamp] at e
  exact ⟨(East.sameSite (by omega) (by omega)).trans h.1,
    (East.sameSite (by omega) (by omega)).trans h.2.1,
    (East.sameSite (by omega) (by omega)).trans h.2.2,e⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
