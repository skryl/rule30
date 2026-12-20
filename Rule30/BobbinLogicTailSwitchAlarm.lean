import Rule30.BobbinLogicTailSwitchHalt
import Rule30.GridRevisitPhaseWheelProgram

/-! Direct transport of the instruction register to Rule 30. The
instruction family has two equivalent compilers. The source uses
ordinary binary appendants. The physical compiler follows the same
register and pair at each half-instruction. The latter consumes the
instruction list, not an arbitrary Bobbin tape. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest.Alarm
open HiddenTile.Register (detector)
open HiddenTile.Ivy.Fifo (line)
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxRecDepth 16000

def reg (b : Bool) : Fin 4 := if b then 1 else 0
def joint (b d : Bool) : Fin 4 := if b then if d then 3 else 2 else reg d
def loadOperand (d : Bool) (i : Fin 4) := joint (decide (i=1)) d
def applyGate (g : Bool → Bool → Bool) (i : Fin 4) : Fin 4 :=
  reg (g (decide (2≤i.val)) (decide (i.val%2=1)))

theorem loaded (b d : Bool) : loadOperand d (reg b)=joint b d := by
  cases b <;> rfl

theorem applied (g : Bool → Bool → Bool) (b d : Bool) :
    applyGate g (joint b d)=reg (g b d) := by
  cases b <;> cases d <;> rfl

def firstHalf (d : Bool) := Wheel.compile (loadOperand d)
def secondHalf (g : Bool → Bool → Bool) := Wheel.compile (applyGate g)
def code (v : List Instruction) :=
  v.flatMap fun a => firstHalf a.operand ++ secondHalf a.gate

theorem size (v : List Instruction) : (code v).length=16*v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [code,List.flatMap_cons,←code,List.length_append,List.length_append,ih,
      firstHalf,secondHalf,Wheel.size,Wheel.size,List.length_cons];omega

theorem append (u v : List Instruction) : code (u++v)=code u++code v :=
  List.flatMap_append

theorem execute_append (u v : List Wheel.Op) (i : Fin 4) :
    Wheel.execute (u++v) i=Wheel.execute v (Wheel.execute u i) := by
  induction u generalizing i with
  | nil => rfl
  | cons x u ih => exact ih _

theorem agreement (v : List Instruction) (b : Bool) :
    Wheel.execute (code v) (reg b)=reg (fold v b) := by
  induction v generalizing b with
  | nil => rfl
  | cons a v ih =>
    rw [code,List.flatMap_cons,←code,execute_append,execute_append,firstHalf,
      secondHalf,Wheel.correct,Wheel.correct,loaded,applied,ih,fold]

def row (v : List Instruction) (b : Bool) := Wheel.install (reg b) (code v)
def duration (n : Nat) := 42352*n+6106
def date (n : Nat) := Dock.date (duration n)
def port (n : Nat) := Wheel.origin (duration n) (16*n)

theorem cost (v : List Instruction) : Wheel.steps (code v)=duration v.length := by
  rw [Wheel.steps,size,duration];omega

theorem periodic (v : List Instruction) (b : Bool) :
    HiddenTile.Restart.Past (row v b) (Wheel.limit (duration v.length) (16*v.length)) ∧
    ∀r,port v.length+122≤r → row v b r=false := by
  have h := Wheel.fixed (reg b) (code v)
  dsimp only at h
  rw [cost,size] at h
  exact h

theorem change_only_launch (v : List Instruction) (r : Int)
    (h : r<port v.length ∨ port v.length+122≤r) : row v true r=row v false r := by
  rcases h with h|h
  · unfold port at h
    unfold row Wheel.install Wheel.launch
    rw [cost,size,if_pos h,if_pos h]
  rw [(periodic v true).2 _ h,(periodic v false).2 _ h]

/-- The fixed 193-site detector is tested on every physical tick. -/
theorem timed (v : List Instruction) (b : Bool) (s : Nat) :
    detector.fires (Rule30.run (row v b) s) ↔
      s=date v.length ∧ ∃t,line source (seed judge v b []) t=[] := by
  rw [row,Wheel.fires,cost,agreement,halts]
  have e : ∀p,reg p=1 ↔ p=true := by decide
  rw [e];rfl

theorem detects (v : List Instruction) (b : Bool) :
    detector.eventually (row v b) ↔ ∃t,line source (seed judge v b []) t=[] := by
  constructor
  · rintro ⟨t,h⟩
    exact ((timed _ _ _).mp h).2
  intro e
  exact ⟨date v.length,(timed _ _ _).mpr ⟨rfl,e⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest.Alarm
