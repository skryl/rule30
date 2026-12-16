import Rule30.DrumEastLampFilterFinite

/-! The logical opcodes depend only on masks and tables. The state
inside the live pair is a reversible reordering, so both generated
bits can be recovered and used in the following transition. -/
namespace Rule30.DrumEast.Lamp.Branch.Filter
open Stream.Reader (view)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem sameCode (f : Transition) (x y : Bool) (i : Nat) :
    (Double.code f x i).1=(Double.code f y i).1 := by
  rw [Double.code,Double.code]
  split
  · rfl
  rw [Double.decode,Double.decode]
  split
  · rfl
  rfl

theorem sameOp (ms : Masks) (fs : Tables) (s t : Nat → Bool) (i : Nat) :
    (plan ms fs s i).1=(plan ms fs t i).1 := by
  rw [plan,plan]
  split
  · rfl
  dsimp only [group]
  split
  · rfl
  split
  · rfl
  exact sameCode ..

theorem commonInstructions (ms : Masks) (fs : Tables) (s t : Nat → Bool) (i : Nat) :
    (silenced (plan ms fs s) i).1=(silenced (plan ms fs t) i).1 := by
  rw [silenced,silenced]
  split
  · exact sameOp ..
  rw [suppress,suppress,sameOp ms fs s t i]
  split
  · rfl
  split
  · rfl
  exact sameOp ..

def sample (x : Row) (j : Nat) : Pair :=
  (view x (87672+94380*j) 517,view x (96252+94380*j) 517)

def undo (m : Gate.Op) (q : Pair) :=
  let y := step 32 false (step (header m).1 (header m).2 q)
  restore m false y.1 y.2

def recover (ms : Masks) (x : Row) (j : Nat) := undo (ms j) (sample x j)

theorem inverse (m : Gate.Op) (q : Pair) : undo m (permute m q)=q :=
  reversible m false q.1 q.2

variable (ms : Masks) (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j t : Nat)

theorem physical :
    sample (row (program ms fs s) a b tail) j=permute (ms j) (runState fs s a b j) := by
  have e := trajectory ms fs s a b j
  rw [show index j=11*j+10+1 by unfold index;omega] at e
  have u := port (program ms fs s) a b tail (11*j+9)
  have v := port (program ms fs s) a b tail (11*j+10)
  rw [show 10452+8580*(11*j+9)=87672+94380*j by omega] at u
  rw [show 10452+8580*(11*j+10)=96252+94380*j by omega] at v
  exact Prod.ext (u.trans (congrArg Prod.fst e)) (v.trans (congrArg Prod.snd e))

theorem recoverState :
    recover ms (row (program ms fs s) a b tail) j=runState fs s a b j := by
  rw [recover,physical,inverse]

theorem reuse :
    let x := row (program ms fs s) a b tail
    let q := recover ms x j
    recover ms x (j+1)=fs j (x (-161026-137940*(j:Int))) q.1 q.2 := by
  dsimp only
  rw [literal,recoverState,recoverState,runState]

def next (ms : Masks) : Masks
  | 0 => 0
  | i+1 => ms i

/-- Monitor the result *after* each transition, with no startup hit. -/
theorem answers :
    test (view (row (program (next ms) fs s) a b tail) t)=true ↔
      ∃j,t=196007+94380*j ∧ Gate.result (ms j) (runState fs s a b (j+1)).1
        (runState fs s a b (j+1)).2=true := by
  rw [hits]
  constructor
  · rintro ⟨i,h,l⟩
    cases i with
    | zero =>
      rw [next,runState] at l
      cases a <;> cases b <;> contradiction
    | succ i => exact ⟨i,by unfold tick at h;omega,l⟩
  rintro ⟨i,h,l⟩
  exact ⟨i+1,by unfold tick;omega,l⟩

/-- A specialization when the programmer also supplies a mask for
each input branch. This version chooses the current mask from the
external input before installation, never using the generated pair. -/
theorem selectedMask (m : Nat → Bool → Gate.Op) :
    test (view (row (program (fun i => m i (s i)) fs s) a b tail) t)=true ↔
      ∃j,t=tick j ∧ Gate.result (m j (s j)) (runState fs s a b j).1
        (runState fs s a b j).2=true := hits ..

end Rule30.DrumEast.Lamp.Branch.Filter
