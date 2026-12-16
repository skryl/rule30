import Rule30.DrumPitchLogicIntakeMixed

/-! A ternary result recurs on the front, a nine-way data lamp and
the rear forever. Each cycle transfers the bit to the rear through
the card's toggle and copies it back into the next front input. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Echo
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def emit (b : Bool) := mk b false
def copy : Update := fun u => emit (rear u)
def cycle := (Stage.nine Pair.card).append (Stage.logic 2 (by decide) copy)
def plan : Stage.Plan := fun _ => cycle

theorem clock (j : Nat) : Stage.offset plan j=94*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Stage.offset,ih,Nat.mul_succ];rfl

theorem preserved (x : Row) (v : Bool) : cycle.result x (emit v)=emit v := by
  cases v <;> rfl

theorem saved (x : Row) (v : Bool) (j : Nat) : Stage.value plan x (emit v) j=emit v := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Stage.value,ih];exact preserved _ _

theorem sent : ∀v,front (emit v)=v ∧ Radix.output Pair.card (emit v) 6=v ∧
    rear (Radix.result Pair.card (emit v))=v := by decide

theorem pulse (f : Ternary.Gate) (a c d : Bool) (tail : Row) (j : Nat) :
    let x := Mixed.row plan a c d tail f emit
    run x (17489+3666*j) (-8065-1692*(j:Int))=f a c d ∧
    run x (18979+3666*j) (-8749-1692*(j:Int))=f a c d ∧
    run x (19595+3666*j) (-9034-1692*(j:Int))=f a c d := by
  have z := Mixed.observe plan a c d tail f emit j
  dsimp only at z
  rw [clock,saved] at z
  let y := Mixed.base plan a c d tail f emit
  let k := 448+94*j
  let b := f a c d
  have r : film (stepBy y k) (-1)=front (emit b) := z.1.1
  have t : Penta.Tern.lamp (film (stepBy y k)) (6*6+2)=Radix.output Pair.card (emit b) 6 :=
    (z.2.1.2 6 (by decide)).1
  have u : film (stepBy (stepBy y k) 54) 2=rear (Radix.result Pair.card (emit b)) :=
    z.2.2.1.2.1
  rw [show y=Mixed.base plan a c d tail f emit by rfl,Mixed.position,(sent b).1] at r
  rw [show y=Mixed.base plan a c d tail f emit by rfl,Mixed.lamp,(sent b).2.1] at t
  rw [show y=Mixed.base plan a c d tail f emit by rfl,←stepBy_add,Mixed.position,(sent b).2.2] at u
  dsimp only
  exact ⟨(East.sameSite (by unfold k;omega) (by unfold k;omega)).trans r,
    (East.sameSite (by unfold k;omega) (by unfold k;omega)).trans t,
    (East.sameSite (by unfold k;omega) (by unfold k;omega)).trans u⟩

/-- One fixed ultimately periodic west works at every visit.
There are no interventions between visits or after initialization. -/
theorem literal (f : Ternary.Gate) (tail : Row) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,8581≤i → x i=tail i) ∧
      ∀a c d j,
        let y := EdgeTrain.put (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) 92 d
        run y (17489+3666*j) (-8065-1692*(j:Int))=f a c d ∧
        run y (18979+3666*j) (-8749-1692*(j:Int))=f a c d ∧
        run y (19595+3666*j) (-9034-1692*(j:Int))=f a c d := by
  let s := Mixed.source plan f emit
  refine ⟨(Ternary.path f).row s false false false tail,
    Mixed.repeating plan false false false tail f emit 0 1 (by decide) (fun _ _ => rfl),
    (Ternary.path f).exterior s false false false tail,?_⟩
  intro a c d j
  dsimp only
  rw [Fold.put]
  exact pulse f a c d tail j

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Echo
