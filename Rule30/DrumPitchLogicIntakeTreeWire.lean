import Rule30.DrumPitchLogicIntakeTreeOrbit

/-! Every source can be tested by setting its actual lamp to a
specified value. The addressed input and all three downstream
lamps then carry that value. This is a write to shared storage. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def edit (x : Row) (j : Nat) (t : Fin 3) (v : Bool) :=
  EdgeTrain.put (run x (17575+2106*j+234*outlet t))
    (-8101-972*(j:Int)-108*↑(outlet t)) v

def Carries (x : Row) (j : Nat) (t : Fin 3) (i : Nat) :=
  Delay.data x j (outlet t)=Delay.input x i ∧
  ∀v,let y := edit x j t v
    run y (2106*(i-j)-(86+234*outlet t)) (-8065-972*(i:Int))=v ∧
    ∀s : Fin 3,run y (2106*(i-j)+234*outlet s-234*outlet t)
      (-8101-972*(i:Int)-108*↑(outlet s))=v

private theorem shiftedEdit (x : Row) (j : Nat) (t : Fin 3) (v : Bool) :
    EdgeTrain.put (run (Penta.Tern.frame (Delay.scene x j) (block t)) 8) (-1) v=
      DrumMirror.Rail.shift (edit x j t v) (18*↑(448+54*j+block t:Nat)) := by
  funext i
  rw [Delay.scene,←compose]
  unfold Penta.Tern.frame
  rw [edit,DrumMirror.Rail.shift,EdgeTrain.put,EdgeTrain.put,
    Recurrent.translate,←run_add,←run_add]
  unfold block
  split <;> split <;> first | rfl | omega | exact East.sameSite (by omega) (by omega)

private def target (x : Row) (j i : Nat) (t : Fin 3) (v : Bool) :=
  film (stepBy (Return.assign (Penta.Tern.frame (Delay.scene x j) (block t)) v)
    (53-block t+54*(i-j-1)))

private theorem position (x : Row) (j i : Nat) (t : Fin 3) (v : Bool) (l : j<i) :
    target x j i t v (-1)=
    run (edit x j t v) (2106*(i-j)-(86+234*outlet t)) (-8065-972*(i:Int)) := by
  rw [target,film,DrumMirror.Rail.shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  unfold block outlet
  exact East.sameSite (by omega) (by omega)

private theorem lamp (x : Row) (j i : Nat) (t s : Fin 3) (v : Bool) (l : j<i) :
    Penta.Tern.lamp (target x j i t v) (block s)=
    run (edit x j t v) (2106*(i-j)+234*outlet s-234*outlet t)
      (-8101-972*(i:Int)-108*↑(outlet s)) := by
  rw [Penta.Tern.lamp,target,film,shifted,←run_add,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  unfold block outlet
  exact East.sameSite (by omega) (by omega)

theorem transfer (p : Delay.Schedule) (f : Ternary.Gate) (r a c d : Bool) (tail : Row)
    (j i : Nat) (t : Fin 3) (l : j<i) (on : p.live j=true) (live : p.live i=true) :
    Carries (row p f r a c d tail) j t i := by
  constructor
  · have e := ((observed p f r a c d tail j).2.2 (outlet t) (by unfold outlet;omega)).1
    rw [e,(pins p f r a c d tail j).1,(pins p f r a c d tail i).1,on,live,
      (by decide : ∀u,(outlet u%3==2)=true) t,Bool.and_true]
  intro v
  have z := (stored p f r a c d tail j).arrival on t v i l live
  dsimp only at z
  rw [revised,panel] at z
  let x := row p f r a c d tail
  have w : target x j i t v (-1)=v ∧ ∀s : Fin 3,Penta.Tern.lamp (target x j i t v) (block s)=v := z
  exact ⟨(position x j i t v l).symm.trans w.1,
    fun s => (lamp x j i t s v l).symm.trans (w.2 s)⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
