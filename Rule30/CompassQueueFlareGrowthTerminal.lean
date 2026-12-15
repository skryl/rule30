import Rule30.CompassQueueFlareProbeCode
import Rule30.CompassQueueFlareGrowthDelay

/-! For an arbitrary nonempty input the last original bit is a
direct reporting alternative except at inert phase two. Omit this
bit from every controller command and take it from the actual Queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Terminal
open Pulse (Word)
open Classify (Seen test)
open ForwardLoom.Switch (applyTo)
open CTS (next)

def init (u : Word) (b : Bool) : Couple.Register :=
  if b=true ∧ u.length%4≠2 then .first else .third

def plan (u : Word) : ProbePlan program where
  age := Focus.duration program u 1
  address := Focus.address u
  init := init u
  commands := Wires.commands (u++[false])
  extra := Delay.gap (u.length+1)

def pick (w : Word) := plan w.dropLast
def code := ProbePlan.code pick
def clock (w : Word) := (pick w).clock (launch 0 w)

theorem chosen (u : Word) (b : Bool) : pick (u++[b])=plan u := by
  rw [pick,List.dropLast_concat]

theorem split (w : Word) : w=[] ∨ ∃ u b, w=u++[b] := by
  induction w with
  | nil => exact .inl rfl
  | cons a w ih =>
    right
    rcases ih with rfl|⟨u,b,rfl⟩
    · exact ⟨[],a,rfl⟩
    exact ⟨a::u,b,rfl⟩

theorem trailing (m j : Nat) (u : Word) (b : Bool) :
    Seen m j (u++[b]) ↔ Seen m j u ∨ ((j+u.length)%4=m ∧ b=true) := by
  induction u generalizing j with
  | nil => simp [Seen]
  | cons a u ih =>
    rw [List.cons_append,Seen,ih,Seen,List.length_cons,
      show j+1+u.length=j+(u.length+1) by omega,or_assoc]

theorem last (u : Word) (b : Bool) :
    test (u++[b]) ↔ (b=true ∧ u.length%4≠2) ∨ test (u++[false]) := by
  rcases show u.length%4=0 ∨ u.length%4=1 ∨ u.length%4=2 ∨ u.length%4=3 by omega with e|e|e|e
  all_goals
    have g : (u.length+1)%4=(u.length%4+1)%4 := by omega
    cases b <;> simp [test,trailing,e,show (u.length+1)%4=_ from g] <;> omega

theorem sticky (w : Word) :
    (Wires.commands w).foldl applyTo .first=.first := by
  rw [Wires.commands,List.foldl_append,List.foldl_append,List.foldl_append,
    Wires.sweep _ (Wires.stableA _),Wires.sweep _ (Wires.stableB _),
    Wires.sweep id (fun _ => rfl),Wires.sweep Wires.raise (fun _ => rfl)]
  have a : Wires.a w.length .first=.first := by unfold Wires.a;split; rfl;split <;> rfl
  have d : Wires.b w.length .first=.first := by unfold Wires.b;split; rfl;split <;> rfl
  simp [a,d,Wires.raise]

theorem outcome (u : Word) (b : Bool) :
    (plan u).outcome b=.first ↔ Halts next target.marked (begin (u++[b])) := by
  rw [Classify.language,last]
  change (Wires.commands (u++[false])).foldl applyTo (init u b)=.first ↔ _
  unfold init
  split
  · rename_i h
    simp [sticky,h]
  rename_i h
  rw [Wires.choice,or_iff_right h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Terminal
