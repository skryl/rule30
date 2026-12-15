import Rule30.DoubleRelayAltStep

/-!
After normalization the source jumps directly from the terminal
cross test to the shared branch, leaving the other side occupied.
This changes a single zero exit in the original ordinary table.
-/
namespace Rule30.Two.RelayAlt
open Loop (PC dec config rate double finish)

def program : PC → Instr PC
  | .cross g => dec g (.give g) .branch
  | pc => Loop.program pc

namespace Stage

def done : Stage → Bool
  | .pair 0 0 | .back 0 0 => true
  | _ => false

theorem done_iff (a : Stage) : a.done=true ↔ a.left=0 := by
  rw [active]
  cases a with
  | pair x y | back x y => cases x <;> cases y <;> simp [done]
  | _ => simp [done]

def source : Stage → Bool → Config PC
  | .pair x y,g => ⟨.first g,x,y⟩
  | .collect r u,g => config (.collect g) g (u+1) r
  | .out r u,g => config (.out g) g r (rate g (u+1))
  | .back r u,g => config (.back g) g u (rate g r)
  | .give r u,g => config (.give g) g r u
  | .move (r+1) u,g => config (.cross g) g (r+1) (u+1)
  | .move 0 u,g => config (.cross (!g)) g (u+1) 0

def at4 : Stage → Bool → Option (Config PC)
  | .collect 0 u,g | .move 0 u,g => some (config .branch g (u+1) 0)
  | .out 0 u,g => some (config (.relief g) g 0 (rate g (u+1)))
  | .back 0 u,g => some (config (.crossStart g) g u 0)
  | _,_ => none

def at5 : Stage → Bool → Option (Config PC)
  | .pair x y,g => some (Two.step program ⟨.first g,x,y⟩)
  | .collect 0 u,true | .move 0 u,true => some ⟨.pull,0,u+1⟩
  | .out 0 u,true => some ⟨.relief2,double u+1,0⟩
  | .back (r+1) u,true => some ⟨.debit2,double r+1,u⟩
  | _,_ => none

/-- The pay checkpoint is expressed in terms of the upcoming launch. -/
def pay : Stage → Bool → Option (Config PC)
  | .collect r u,g => some (config (.pay g) g u r)
  | .out r u,g => some (config (.raise g) g r (rate g u))
  | .back r (u+1),g => some (config (.refund g) g u (rate g r))
  | _,_ => none

def extra : Stage → Bool → Option (Config PC)
  | .out r u,true => some ⟨.twice,double u+1,r⟩
  | _,_ => none

def checkpoint (a : Stage) (g : Bool) (t : Nat) : Option (Config PC) :=
  if t=0 then some (a.source g)
  else if t=4 then a.at4 g
  else if t=5 then a.at5 g
  else if t=8 ∧ a.done then some (finish g)
  else if t=524 then a.next.pay (a.pick g)
  else if t=525 then a.next.extra (a.pick g)
  else none

end Stage

abbrev ListStep := List (Nat × Config PC)

def insertAt (t : Nat) (c : Option (Config PC)) (xs : ListStep) : ListStep :=
  match c with
  | none => xs
  | some x => (t,x)::xs

def trace (a : Stage) (g : Bool) :=
  insertAt 4 (a.at4 g) (insertAt 5 (a.at5 g)
    (if a.done then [(8,finish g)] else
      insertAt 524 (a.next.pay (a.pick g)) (insertAt 525 (a.next.extra (a.pick g)) [])))

inductive Chain (a : Stage) (g : Bool) : Nat → Config PC → ListStep → Prop
  | last (e : a.done=true) : Chain a g 8 (finish g) []
  | next {t q} (e : a.done=false) (time : t≤525) (active : q.pc≠.stop)
      (step : Two.step program q=a.next.source (a.pick g)) : Chain a g t q []
  | move {t q u v xs} (later : t<u) (time : u≤525) (active : q.pc≠.stop)
      (step : Two.step program q=v) (more : Chain a g u v xs) : Chain a g t q ((u,v)::xs)

private theorem positive (a : Stage) (g : Bool) :
    Chain a g 0 (a.source g) (trace a g) := by
  cases a
  case' pair x y => cases g <;> cases x <;> cases y
  case' collect r u => cases g <;> cases r
  case' out r u => cases g <;> cases r
  case' give r u => cases g <;> cases r
  case' move r u => cases g <;> cases r
  case' back r u => cases g <;> cases r <;> cases u
  all_goals
    repeat' first
      | exact .last rfl
      | exact .next rfl (by decide) (by intro h;contradiction) rfl
      | refine .move (by decide) (by decide) (by intro h;contradiction) rfl ?_

theorem table (a : Stage) (g : Bool) : Chain a g 0 (a.source g) (trace a g) := positive a g

end Rule30.Two.RelayAlt
