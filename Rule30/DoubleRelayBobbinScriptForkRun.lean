import Rule30.DoubleRelayBobbinScriptSource

/-! A delayed program choice on one fixed script interpreter. The two runs share arbitrarily many successful decrements followed by one zero test before diverging. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Fork
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

/-- Both tables start at label three and count Y down to zero.
The subsequent jump to label zero distinguishes halt and growth. -/
def table (grow : Bool) : Table 4 := fun i =>
  match i.val with
  | 0 => if grow then .incX 0 else .halt
  | 1 => if grow then .incX 2 else .halt
  | 2 => if grow then .incX 0 else .decX 1 1
  | _ => .decY 3 0

def start (x y : Nat) : State 4 := ⟨3,x,y⟩
def exit (x : Nat) : State 4 := ⟨0,x,0⟩

theorem common (grow : Bool) (x y n : Nat) (h : n≤y) :
    iterateSource (Two.step (table grow)) (start x y) n=start x (y-n) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    cases y with
    | zero => omega
    | succ y => rw [Nat.succ_sub_succ];exact ih y (by omega)

theorem jump (grow : Bool) (x y : Nat) :
    iterateSource (Two.step (table grow)) (start x y) (y+1)=exit x := by
  induction y with
  | zero => rfl
  | succ y ih => exact ih

theorem endless (x n : Nat) :
    iterateSource (Two.step (table true)) (exit x) n=exit (x+n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterateSource,show Two.step (table true) (exit x)=exit (x+1) from rfl,ih]
    rw [show x+1+n=x+(n+1) by omega]

theorem later (x y n : Nat) :
    iterateSource (Two.step (table true)) (start x y) (y+1+n)=exit (x+n) := by
  induction y with
  | zero => rw [Nat.succ_add,Nat.zero_add];exact endless x n
  | succ y ih => rw [Nat.succ_add];exact ih

theorem outcome (grow : Bool) (x y : Nat) :
    Halts (Two.step (table grow)) (Two.stopped (table grow)) (start x y) ↔ grow=false := by
  cases grow
  · refine ⟨fun _ => rfl,fun _ => ⟨y+1,?_⟩⟩
    rw [jump];rfl
  refine ⟨?_,by simp⟩
  rintro ⟨n,h⟩
  by_cases e : n≤y
  · rw [common true x y n e] at h
    change Two.Instr.decY (3 : Fin 4) 0=.halt at h
    contradiction
  rw [show n=y+1+(n-(y+1)) by omega,later] at h
  change Two.Instr.incX (0 : Fin 4)=.halt at h
  contradiction

theorem fixed (grow : Bool) (x y : Nat) :
    Halts CTS.next CTS.halted (CTS.initial source (input (table grow) (start x y))) ↔
      grow=false :=
  (Script.fixed _ _).trans (outcome ..)

theorem moving (grow : Bool) (x y : Nat) :
    report (board (table grow) (start x y)) ↔ grow=false :=
  (Script.moving _ _).trans (outcome ..)

end Rule30.DoubleRelay.Bobbin.Script.Fork
