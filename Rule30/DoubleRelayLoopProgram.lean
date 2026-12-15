import Rule30.DoubleRelayLoopStep

/-!
A fixed ordinary counter table. At the same branch label a nonempty
X is copied into Y, and a nonempty Y is doubled into X. The return
debits one or two units per restored unit, with the first omitted.
Two sweeps of the new amount restore the starting orientation.
-/
namespace Rule30.Two.Loop

inductive PC
  | first (g : Bool)
  | second (g z : Bool)
  | pay (g : Bool)
  | collect (g : Bool)
  | branch
  | pull
  | raise (g : Bool)
  | twice
  | out (g : Bool)
  | relief (g : Bool)
  | relief2
  | back (g : Bool)
  | debit2
  | refund (g : Bool)
  | crossStart (g : Bool)
  | give (g : Bool)
  | cross (g : Bool)
  | homeStart (g : Bool)
  | keep (g : Bool)
  | home (g : Bool)
  | stop
  | sink
  deriving DecidableEq, Repr

def dec (g : Bool) (nz z : PC) : Instr PC := if g then .decY nz z else .decX nz z
def inc (g : Bool) (p : PC) : Instr PC := if g then .incY p else .incX p
def endPC (g : Bool) : PC := if g then .sink else .stop

def program : PC → Instr PC
  | .first g => dec g (.second g false) (.second g true)
  | .second g z => dec (!g) (if z then .pay g else .first (!g))
      (if z then endPC g else .pay (!g))
  | .pay g => inc g (.collect g)
  | .collect g => dec (!g) (.pay g) .branch
  | .branch => .decX (.raise false) .pull
  | .pull => .decY (.raise true) .sink
  | .raise g => inc (!g) (if g then .twice else .out g)
  | .twice => .incX (.out true)
  | .out g => dec g (.raise g) (.relief g)
  | .relief g => dec (!g) (if g then .relief2 else .back g) .sink
  | .relief2 => .decX (.back true) .sink
  | .back g => dec (!g) (if g then .debit2 else .refund g) (.crossStart g)
  | .debit2 => .decX (.refund true) .sink
  | .refund g => inc g (.back g)
  | .crossStart g => dec g (.give g) (endPC g)
  | .give g => inc (!g) (.cross g)
  | .cross g => dec g (.give g) (.homeStart g)
  | .homeStart g => dec (!g) (.keep g) .sink
  | .keep g => inc g (.home g)
  | .home g => dec (!g) (.keep g) .branch
  | .stop => .halt
  | .sink => .decX .sink .sink

def double : Nat → Nat
  | 0 => 0
  | n+1 => double n+2

theorem double_eq (n : Nat) : double n=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [double,ih];omega

def rate (g : Bool) (n : Nat) := if g then double n else n
def config (p : PC) (g : Bool) (x y : Nat) : Config PC :=
  if g then ⟨p,y,x⟩ else ⟨p,x,y⟩

def finish (g : Bool) : Config PC := ⟨endPC g,0,0⟩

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
  | .cross r u,g => config (.cross g) g r (u+1)
  | .home r u,g => config (.home g) g (u+1) r

def at4 : Stage → Bool → Option (Config PC)
  | .collect 0 u,g | .home 0 u,g => some (config .branch g (u+1) 0)
  | .out 0 u,g => some (config (.relief g) g 0 (rate g (u+1)))
  | .back 0 u,g => some (config (.crossStart g) g u 0)
  | .cross 0 u,g => some (config (.homeStart g) g 0 (u+1))
  | _,_ => none

def at5 : Stage → Bool → Option (Config PC)
  | .pair x y,g => some (Two.step program ⟨.first g,x,y⟩)
  | .collect 0 u,true | .home 0 u,true => some ⟨.pull,0,u+1⟩
  | .out 0 u,true => some ⟨.relief2,double u+1,0⟩
  | .back (r+1) u,true => some ⟨.debit2,double r+1,u⟩
  | _,_ => none

/-- The pay checkpoint is expressed in terms of the upcoming launch. -/
def pay : Stage → Bool → Option (Config PC)
  | .collect r u,g => some (config (.pay g) g u r)
  | .out r u,g => some (config (.raise g) g r (rate g u))
  | .back r (u+1),g => some (config (.refund g) g u (rate g r))
  | .cross r u,g => some (config (.give g) g r u)
  | .home r u,g => some (config (.keep g) g u r)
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
  case' cross r u => cases g <;> cases r
  case' home r u => cases g <;> cases r
  case' back r u => cases g <;> cases r <;> cases u
  all_goals
    repeat' first
      | exact .last rfl
      | exact .next rfl (by decide) (by intro h;contradiction) rfl
      | refine .move (by decide) (by decide) (by intro h;contradiction) rfl ?_

theorem table (a : Stage) (g : Bool) : Chain a g 0 (a.source g) (trace a g) := positive a g

end Rule30.Two.Loop
