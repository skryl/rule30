import Rule30.DrumPitchLogicIntakeDelayOrbit

/-! The data lamp in one active slot controls the front pin and
updated phase of the next active slot, at any permitted gap. The
counterfactual run changes just that one lamp. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def edit (x : Row) (j : Nat) (v : Bool) :=
  EdgeTrain.put (run x (19447+2106*j)) (-8965-972*(j:Int)) v

def Carries (x : Row) (j i : Nat) :=
  data x j 8=input x i ∧
  ∀v,let y := edit x j v
    run y (2106*(i-j)-1958) (-8065-972*(i:Int))=v ∧
    run y (2106*(i-j)-1958) (-8062-972*(i:Int))=xor (phaseAt x j) v ∧
    run y (2106*(i-j)) (-8965-972*(i:Int))=v

private theorem shiftedEdit (x : Row) (j : Nat) (v : Bool) :
    EdgeTrain.put (run (Penta.Tern.frame (scene x j) 50) 8) (-1) v=
      DrumMirror.Rail.shift (edit x j v) (18*↑(498+54*j:Nat)) := by
  funext i
  rw [scene,←compose,show 448+54*j+50=498+54*j by omega]
  unfold Penta.Tern.frame
  rw [edit,DrumMirror.Rail.shift,EdgeTrain.put,EdgeTrain.put,
    Recurrent.translate,←run_add,←run_add]
  split <;> split <;> first | rfl | omega | exact East.sameSite (by omega) (by omega)

private def target (x : Row) (j n : Nat) (v : Bool) :=
  film (stepBy (Return.assign (Penta.Tern.frame (scene x j) 50) v) (3+54*n))

private theorem position (x : Row) (j n : Nat) (v : Bool) (i : Int) :
    target x j n v i=
    run (edit x j v) (148+2106*n) (i-18*↑(448+54*(j+1+n):Nat)) := by
  rw [target,film,DrumMirror.Rail.shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

private theorem lamp (x : Row) (j n : Nat) (v : Bool) :
    Penta.Tern.lamp (target x j n v) 50=
    run (edit x j v) (2106*(n+1)) (-8965-972*↑(j+1+n:Nat)) := by
  rw [Penta.Tern.lamp,target,film,shifted,←run_add,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

theorem transfer (p : Schedule) (f : Ternary.Gate) (r a c d : Bool) (tail : Row)
    (j n : Nat) (start : p.live j=true) (dark : ∀i,i<n → p.live (j+1+i)=false)
    (finish : p.live (j+1+n)=true) : Carries (row p f r a c d tail) j (j+1+n) := by
  constructor
  · have t := ((observed p f r a c d tail j).2.2 8 (by decide)).1
    rw [(pins p f r a c d tail j).1,start,Bool.true_and] at t
    rw [t,(pins p f r a c d tail (j+1+n)).1,finish]
    rfl
  intro v
  have z := (stored p f r a c d tail j).arrival start v n dark finish
  dsimp only at z
  rw [revised,panel,←(pins p f r a c d tail j).2] at z
  let x := row p f r a c d tail
  have w : target x j n v (-1)=v ∧ target x j n v 2=xor (phaseAt x j) v ∧
      Penta.Tern.lamp (target x j n v) 50=v := z
  rw [position,position,lamp] at w
  dsimp only
  exact ⟨(East.sameSite (by omega) (by omega)).trans w.1,
    (East.sameSite (by omega) (by omega)).trans w.2.1,
    (East.sameSite (by omega) (by omega)).trans w.2.2⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
