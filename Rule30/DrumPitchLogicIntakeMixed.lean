import Rule30.DrumPitchLogicIntakeStage
import Rule30.DrumPitchLogicIntakeTernary

/-! Arbitrary sequences of different stages follow an intake decoder.
The offset clock counts blocks and can have a different increment at
each stage. A ternary gate can initialize any such sequence. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Mixed
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable (decoder : Fold) (p : Stage.Plan) (a c d : Bool) (tail : Row)

theorem start : Stage.Stored p 0
    (stepBy (decoder.base (Stage.source p) a c d tail) decoder.stop) (decoder.result a c d) :=
  fun m => (decoder.transfer (Stage.source p) a c d tail m).1

theorem installed (j : Nat) :
    let x := decoder.base (Stage.source p) a c d tail
    Stage.Stored p j (stepBy x (decoder.stop+Stage.offset p j))
      (Stage.value p (stepBy x decoder.stop) (decoder.result a c d) j) := by
  dsimp only
  rw [stepBy_add]
  exact (start decoder p a c d tail).atStep j

theorem periodic (k r : Nat) (hr : 0<r) (cycle : ∀j,k≤j → p (j+r)=p j) :
    Rotor.Front.Pulse.eventuallyRepeats (decoder.row (Stage.source p) a c d tail) := by
  let s := (Stage.source p).script
  have same (j m : Nat) (l : k≤j) : Supply.tape s (j+r) m=Supply.tape s j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+r+1=j+1+r by omega,ih _ (by omega)]
      simp only [s,Stage.source,cycle j l]
  have pos := Stage.offset_pos p k r hr
  let u := decoder.stop+Stage.offset p (k+r)
  let v := decoder.stop+Stage.offset p k
  have e : v<u := by unfold u v;omega
  apply Rotor.Front.Pulse.half_period (39*u) (39*v) (57*(u-v)) (-7-57*(u:Int)) (by omega)
  intro i l
  let z := i+7+57*(u:Int)
  have neg : z<0 := by unfold z;omega
  have w := (installed decoder p a c d tail (k+r)).west z neg
  have t := (installed decoder p a c d tail k).west z neg
  rw [stepBy,Recurrent.frame,Supply.west,same k _ (Nat.le_refl _)] at w
  rw [stepBy,Recurrent.frame,Supply.west] at t
  rw [Ruler.frame,Ruler.frame,Fold.row,shifted,shifted]
  refine Eq.trans ?_ ((w.trans t.symm).trans ?_)
  · exact East.sameSite (by unfold u;omega) (by unfold z u;omega)
  exact East.sameSite (by unfold v;omega) (by unfold z u v;omega)

variable (f : Ternary.Gate) (emit : Bool → Data)

def plan : Stage.Plan
  | 0 => Stage.logic 2 (by decide) (fun u => emit (Ternary.applyBit (Ternary.table f) u))
  | j+1 => p j

def source := Stage.source (plan p f emit)
def base := (Ternary.path f).base (source p f emit) a c d tail
def row := (Ternary.path f).row (source p f emit) a c d tail

theorem continuation (j m : Nat) :
    Supply.tape (source p f emit).script (j+1) m=Supply.tape (Stage.source p).script j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [Supply.tape,Supply.tape,ih]
    rfl

theorem ready : Stage.Stored p 0 (stepBy (base p a c d tail f emit) 448) (emit (f a c d)) := by
  have z := (start (Ternary.path f) (plan p f emit) a c d tail).issue.1
  change Stage.Stored (plan p f emit) 1 (stepBy (stepBy (base p a c d tail f emit) 408) 40)
    (emit (Ternary.applyBit (Ternary.table f)
      (Ternary.output (Ternary.branch (Ternary.table f)) a c d))) at z
  rw [Ternary.lookup,←stepBy_add] at z
  intro m
  rw [←continuation p f emit]
  exact z m

theorem observe (j : Nat) :
    let x := base p a c d tail f emit
    let y := stepBy x (448+Stage.offset p j)
    let u := Stage.value p (stepBy x 448) (emit (f a c d)) j
    Pins (film y) u ∧ (p j).signals y u := by
  dsimp only
  rw [stepBy_add]
  exact (ready p a c d tail f emit).observe j

theorem position (k : Nat) (i : Int) :
    film (stepBy (base p a c d tail f emit) k) i=
    run (row p a c d tail f emit) (17+39*k) (i-18*(k:Int)) := by
  rw [place,base,←Fold.frameAt,Fold.location]
  rfl

theorem lamp (k j : Nat) :
    Penta.Tern.lamp (film (stepBy (base p a c d tail f emit) k)) j=
    run (row p a c d tail f emit) (25+39*(k+j)) (-1-18*(↑(k+j:Nat):Int)) := by
  rw [place,←atLamp,←compose,base,←Fold.frameAt,atLamp,Penta.Tern.lamp,Fold.grid,
    ←run_add]
  exact East.sameSite (by omega) (by omega)

theorem repeating (k r : Nat) (hr : 0<r) (cycle : ∀j,k≤j → p (j+r)=p j) :
    Rotor.Front.Pulse.eventuallyRepeats (row p a c d tail f emit) := by
  apply periodic (Ternary.path f) (plan p f emit) a c d tail (k+1) r hr
  intro j hj
  obtain _ | j := j
  · omega
  rw [show j+1+r=j+r+1 by omega,plan,plan,cycle _ (by omega)]

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Mixed
