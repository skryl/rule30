import Rule30.TrackFlagWalkClock

/-! The finite reader as a transition table. One initial state and
nine Boolean storage bits suffice. The transition takes neither a
time, a program, a position nor an actual displacement. The separate
site calculation depends only on t and the fixed interpreter. -/
namespace Rule30.TrackFlag.Walk.Reader
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Glide (Starts firstRule)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2100000

structure Triple where
  left : Bool
  middle : Bool
  right : Bool

structure Memory where
  old : Triple
  one : Bool
  two : Bool
  three : Bool
  four : Bool
  five : Bool
  enabled : Bool

abbrev State := Option Memory

def transition (s : State) (u : Triple) : State × Bool :=
  match s with
  | none => (some ⟨u,false,false,false,false,false,false⟩,false)
  | some m =>
    let tag := stopped m.old.left m.old.middle m.old.right u.left u.middle u.right
    let active := m.five && m.three
    let data := u.left || u.middle
    let next := (active || m.enabled) && !data
    (some ⟨u,tag,m.one,m.two,m.three,m.four,next⟩,m.enabled && data && tag)

def state (f : Nat → Triple) : Nat → State
  | 0 => none
  | t+1 => (transition (state f t) (f t)).1

def hit (f : Nat → Triple) (t : Nat) := (transition (state f t) (f t)).2

def input (p : CTS.Program) (x : Row) (t : Nat) : Triple :=
  let i := address p t
  ⟨run x t i,run x t (i+1),run x t (i+2)⟩

def model (p : CTS.Program) (x : Row) : Nat → State
  | 0 => none
  | t+1 => some ⟨input p x t,seen p x t,seen p x (t-1),seen p x (t-2),seen p x (t-3),
      seen p x (t-4),armed (key p x) (high p x) (t+1)⟩

theorem sample (p : CTS.Program) (x : Row) (t : Nat) :
    input p x t=⟨view p x t 0,view p x t 1,view p x t 2⟩ := by
  simp only [input,addressCorrect,view,Int.add_zero]

theorem rule (p : CTS.Program) (x : Row) (t : Nat) :
    transition (model p x t) (input p x t)=(model p x (t+1),alarm p x t) := by
  cases t with
  | zero => simp [transition,model,alarm,armed,key,seen]
  | succ t =>
    simp only [model,transition,alarm,armed,sample,key,high,seen,Nat.succ_ne_zero,if_false,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    try rfl

theorem stored (p : CTS.Program) (x : Row) (t : Nat) :
    state (input p x) t=model p x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state,ih,rule]

theorem reports (p : CTS.Program) (x : Row) (t : Nat) :
    hit (input p x) t=alarm p x t := by
  rw [hit,stored,rule]

theorem atTick {p : CTS.Program} (a : Starts p) (w : Word) (t : Nat) :
    hit (input p ((Queue.code p).row w)) t=true ↔
    ∃e,valid p e ∧ wins p w e ∧ t=finish p e := by
  rw [reports,Walk.atTick a]

theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))
    (∃t,cut<t ∧ hit (input Fixed.source x) t=true) ↔ Two.CM.Terminates p s := by
  simp only [reports]
  exact Walk.cm2 p s cut

theorem twinCM (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    let x := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)
    (∃t,cut<t ∧ hit (input Twin.Fixed.program x) t=true) ↔ Two.CM.Terminates p s := by
  simp only [reports]
  exact Walk.twinCM p s cut

end Rule30.TrackFlag.Walk.Reader
