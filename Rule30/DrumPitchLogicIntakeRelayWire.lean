import Rule30.DrumPitchLogicIntakeRelayOrbit

/-! At each eligible lamp the two post-edit trajectories have
different returning fronts and identical returning rear phases.
The intermediate receipts carry the preserved bit and the new
parity in that order. All sites below are raw Rule 30 cells. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def edit (x : Row) (j : Nat) (v : Bool) :=
  EdgeTrain.put (run x (6655+2106*j)) (-3061-972*(j:Int)) v

def Reads (y : Row) (j i : Nat) (b q : Bool) :=
  run y (2106*(i-j)-1958) (-2161-972*(i:Int))=b ∧
  run y (2106*(i-j)-1958) (-2158-972*(i:Int))=q ∧
  run y (2106*(i-j)) (-3061-972*(i:Int))=b

def Carries (x : Row) (j k l i : Nat) :=
  data x j 8=input x i ∧ phaseAt x i=phaseAt x j ∧
  ∀v,let y := edit x j v
    let q := phaseAt x j
    Reads y j k q (xor q v) ∧ Reads y j l (xor q v) v ∧ Reads y j i v q

private theorem shiftedEdit (x : Row) (j : Nat) (v : Bool) :
    EdgeTrain.put (run (Penta.Tern.frame (scene x j) 50) 8) (-1) v=
      DrumMirror.Rail.shift (edit x j v) (18*↑(170+54*j:Nat)) := by
  funext i
  rw [scene,←compose,show 120+54*j+50=170+54*j by omega]
  unfold Penta.Tern.frame
  rw [edit,DrumMirror.Rail.shift,EdgeTrain.put,EdgeTrain.put,
    Recurrent.translate,←run_add,←run_add]
  split <;> split <;> first | rfl | omega | exact East.sameSite (by omega) (by omega)

private def target (x : Row) (j i : Nat) (v : Bool) :=
  film (stepBy (Return.assign (Penta.Tern.frame (scene x j) 50) v) (3+54*(i-j-1)))

private theorem position (x : Row) (j i : Nat) (v : Bool) (m : Int) (l : j<i) :
    target x j i v m=
    run (edit x j v) (2106*(i-j)-1958) (m-18*↑(120+54*i:Nat)) := by
  rw [target,film,DrumMirror.Rail.shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

private theorem lamp (x : Row) (j i : Nat) (v : Bool) (l : j<i) :
    Penta.Tern.lamp (target x j i v) 50=
    run (edit x j v) (2106*(i-j)) (-3061-972*(i:Int)) := by
  rw [Penta.Tern.lamp,target,film,shifted,←run_add,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

private theorem arriveAt {p : Delay.Schedule} {a c : Bool} {tail : Row} {j i : Nat}
    {b q v : Bool}
    (z : Loaded p i (fromLamp (atSlot p a c tail j) j i v) (mk b q))
    (l : j<i) (on : p.live i=true) :
    Reads (edit (row p a c tail) j v) j i b q := by
  have w := z.enter on
  rw [fromLamp,Delay.revised,panel,(by decide : ∀r s,front (mk r s)=r),
    (by decide : ∀r s,rear (mk r s)=s)] at w
  let x := row p a c tail
  have d : target x j i v (-1)=b ∧ target x j i v 2=q ∧ Penta.Tern.lamp (target x j i v) 50=b := w
  rw [position _ _ _ _ _ l,position _ _ _ _ _ l,lamp _ _ _ _ l] at d
  exact ⟨(East.sameSite (by omega) (by omega)).trans d.1,
    (East.sameSite (by omega) (by omega)).trans d.2.1,d.2.2⟩

theorem transfer (p : Delay.Schedule) (a c : Bool) (tail : Row) {P n : Nat}
    (h : Through p P (dates P (n+3))) :
    Carries (row p a c tail) (dates P n) (dates P (n+1)) (dates P (n+2)) (dates P (n+3)) := by
  have z := leg h
  have t := leg (n:=n+1) (h.prefix (Nat.le_of_lt z.lt))
  have w := leg (n:=n) (h.prefix (Nat.le_trans (Nat.le_of_lt t.lt) (Nat.le_of_lt z.lt)))
  have s := Nat.lt_trans w.lt t.lt
  have r := Nat.lt_trans s z.lt
  have f := h.prefix (Nat.le_of_lt r)
  have x := received p a c tail f
  have y := received p a c tail h
  rw [repeats] at y
  refine ⟨?_,y.2.trans x.2.symm,?_⟩
  · rw [((observed p a c tail _).2.2 8 (by decide)).1,x.1,y.1]
    rfl
  intro v
  dsimp only
  rw [x.2]
  obtain ⟨a',b',c'⟩ := (visited p a c tail f).returned w t z v
  exact ⟨arriveAt a' w.lt w.finish,arriveAt b' s t.finish,arriveAt c' r z.finish⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
