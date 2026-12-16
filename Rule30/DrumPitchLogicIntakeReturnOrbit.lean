import Rule30.DrumPitchLogicIntakeReturn

/-! On one ordinary orbit, a computed three-input function returns
through the last data lamp of a nine-way card. A separate intervention
at that exact lamp, at any visit, sets every later return. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Return
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def Visit (x : Row) (j : Nat) (b : Bool) :=
  run x (17489+3666*j) (-8065-1692*(j:Int))=b ∧
  run x (19447+3666*j) (-8965-1692*(j:Int))=b ∧
  run x (19595+3666*j) (-9034-1692*(j:Int))=b

def edit (x : Row) (j : Nat) (v : Bool) :=
  EdgeTrain.put (run x (19447+3666*j)) (-8965-1692*(j:Int)) v

def Response (x : Row) (j : Nat) (v : Bool) :=
  let y := edit x j v
  run y 148 (-9034-1692*(j:Int))=v ∧
  ∀n : Nat,
    run y (1708+3666*n) (-9757-1692*↑(j+n:Nat))=v ∧
    run y (3666+3666*n) (-10657-1692*↑(j+n:Nat))=v ∧
    run y (3814+3666*n) (-10726-1692*↑(j+n:Nat))=v

private theorem shiftedEdit (x : Row) (j : Nat) (v : Bool) :
    EdgeTrain.put (run (Penta.Tern.frame (run x 17) (498+94*j)) 8) (-1) v=
      DrumMirror.Rail.shift (edit x j v) (18*↑(498+94*j:Nat)) := by
  funext i
  unfold Penta.Tern.frame
  rw [edit,DrumMirror.Rail.shift,EdgeTrain.put,EdgeTrain.put,
    Recurrent.translate,←run_add,←run_add]
  split <;> split <;> first | rfl | omega | exact East.sameSite (by omega) (by omega)

private theorem point (x : Row) (j : Nat) (v : Bool) (d : Nat) (i : Int) :
    film (stepBy (assign (Penta.Tern.frame (run x 17) (498+94*j)) v) d) i=
    run (edit x j v) (31+39*d) (i-18*↑(499+94*j+d:Nat)) := by
  rw [film,DrumMirror.Rail.shift,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,←run_add,
    assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

private theorem lamp (x : Row) (j : Nat) (v : Bool) (d : Nat) :
    Penta.Tern.lamp (film (stepBy (assign (Penta.Tern.frame (run x 17) (498+94*j)) v) d)) 50=
    run (edit x j v) (39+39*(d+50)) (-1-18*↑(549+94*j+d:Nat)) := by
  rw [Penta.Tern.lamp,film,shifted,←run_add,stepBy]
  unfold Recurrent.frame
  rw [Recurrent.translate,
    ←run_add,assign,shifted,←run_add,shiftedEdit,shifted]
  exact East.sameSite (by omega) (by omega)

variable (f : Ternary.Gate) (a c d : Bool) (tail : Row) (j : Nat)

def row := Mixed.row plan a c d tail f Echo.emit
def base := Mixed.base plan a c d tail f Echo.emit

theorem ready : Stage.Stored plan j (stepBy (base f a c d tail) (448+94*j))
    (Echo.emit (f a c d)) := by
  have z := later (Mixed.ready plan a c d tail f Echo.emit) j
  rw [←stepBy_add,Nat.zero_add] at z
  exact z

theorem visit : Visit (row f a c d tail) j (f a c d) := by
  obtain ⟨r,t,u⟩ := readings (ready f a c d tail j)
  rw [base,Mixed.position] at r
  rw [base,Mixed.lamp] at t
  rw [base,←stepBy_add,Mixed.position] at u
  exact ⟨(East.sameSite (by omega) (by omega)).trans r,
    (East.sameSite (by omega) (by omega)).trans t,
    (East.sameSite (by omega) (by omega)).trans u⟩

theorem response (v : Bool) : Response (row f a c d tail) j v := by
  have z := write (ready f a c d tail j) v
  have frameAt : Penta.Tern.frame (film (stepBy (base f a c d tail) (448+94*j))) 50=
      Penta.Tern.frame (run (row f a c d tail) 17) (498+94*j) := by
    rw [place,←compose,base,Mixed.base,←Fold.frameAt,
      show 448+94*j+50=498+94*j by omega]
    rfl
  dsimp only at z
  rw [frameAt] at z
  have w := z.2.1
  rw [point] at w
  refine ⟨(East.sameSite (by omega) (by omega)).trans w,?_⟩
  intro n
  obtain ⟨r,t,u⟩ := readings (later z.2.2 n)
  rw [←stepBy_add,point] at r
  rw [←stepBy_add,lamp] at t
  rw [←stepBy_add,←stepBy_add,point] at u
  exact ⟨(East.sameSite (by omega) (by omega)).trans r,
    (East.sameSite (by omega) (by omega)).trans t,
    (East.sameSite (by omega) (by omega)).trans u⟩

/-- The ordinary observations and all single-site counterfactuals
share the same initial row and the same three independent sites. -/
theorem literal :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,8581≤i → x i=tail i) ∧
      ∀a c d j,
        let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        Visit y j (f a c d) ∧ ∀v,Response y j v := by
  let s := Mixed.source plan f Echo.emit
  refine ⟨(Ternary.path f).row s false false false tail,
    Mixed.repeating plan false false false tail f Echo.emit 0 1 (by decide) (fun _ _ => rfl),
    (Ternary.path f).exterior s false false false tail,?_⟩
  intro a c d j
  dsimp only
  rw [Fold.put]
  exact ⟨visit f a c d tail j,response f a c d tail j⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Return
