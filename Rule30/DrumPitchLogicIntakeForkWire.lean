import Rule30.DrumPitchLogicIntakeForkOrbit

/-! Editing either candidate lamp at the root or the chosen outlet
of any later candidate controls the exact addressed input. This
includes writing either value to an initially dark outlet. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def edit (x : Row) (j k : Nat) (v : Bool) :=
  EdgeTrain.put (run x (4783+2106*j+234*k)) (-2197-972*(j:Int)-108*(k:Int)) v

def arrival (y : Row) (j k i : Nat) :=
  run y (2106*(i-j)-(86+234*k)) (-2161-972*(i:Int))

def Carries (x : Row) (j k i : Nat) :=
  Relay.data x j k=Relay.input x i ∧ ∀v,arrival (edit x j k v) j k i=v

private theorem shiftedEdit (x : Row) (j k : Nat) (v : Bool) :
    EdgeTrain.put (run (Penta.Tern.frame (Relay.scene x j) (6*k+2)) 8) (-1) v=
      DrumMirror.Rail.shift (edit x j k v) (18*↑(120+54*j+(6*k+2):Nat)) := by
  funext i
  rw [Relay.scene,←compose]
  unfold Penta.Tern.frame
  rw [edit,DrumMirror.Rail.shift,EdgeTrain.put,EdgeTrain.put,
    Recurrent.translate,←run_add,←run_add]
  split <;> split <;> first | rfl | omega | exact East.sameSite (by omega) (by omega)

private def target (x : Row) (j k i : Nat) (v : Bool) :=
  film (stepBy (Return.assign (Penta.Tern.frame (Relay.scene x j) (6*k+2)) v)
    (53-(6*k+2)+54*(i-j-1)))

private theorem position (x : Row) (j k i : Nat) (v : Bool) (l : j<i) (small : k≤8) :
    target x j k i v (-1)=arrival (edit x j k v) j k i := by
  rw [target,film,DrumMirror.Rail.shift,stepBy,arrival]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,Return.assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

variable (p : Delay.Schedule) (a : Bool) (tail : Row) {P n : Nat}

theorem switched (w v : Bool) (h : Through p P (date P w n)) (i : Nat) (l : date P w n<i) :
    arrival (edit (row p a tail) (date P w n) (digit (phaseAt w n)) v)
      (date P w n) (digit (phaseAt w n)) i=Relay.input (row p (select w v) tail) i := by
  obtain ⟨on,m⟩ := clockAt w h
  have b : active (mode p (date P w n)) w=true := by rw [m];exact (fires w n).1
  have z := ((stored p a tail _).write on b v).2.later (i-date P w n-1)
  rw [show date P w n+1+(i-date P w n-1)=i by omega,←stepBy_add,revised,panel,
    block,branch,m,(fires w n).2] at z
  rw [←position _ _ _ _ _ l (bounds _).2,(pins p (select w v) tail i).1]
  exact z.next.2.1

theorem transfer (w : Bool) (h : Through p P (date P w (n+1))) :
    Carries (row p a tail) (date P w n) (digit (phaseAt w n)) (date P w (n+1)) := by
  have l := advances P w n
  have t := h.prefix (Nat.le_of_lt l)
  refine ⟨(sent p a tail w t).trans (received p a tail w h).symm,?_⟩
  intro v
  rw [switched p a tail w v t _ l,received p (select w v) tail w h,selected]

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
