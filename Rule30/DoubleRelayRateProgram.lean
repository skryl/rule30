import Rule30.DoubleRelayRateStep

/-!
The common instruction receives either X=2w,Y=0 or X=0,Y=3w.
Skip the first group. The remaining groups transfer at the other
rate and become operands for the next visit to the same label.
-/
namespace Rule30.Two.RelayRate

inductive PC
  | first (g : Bool)
  | second (g z : Bool)
  | pay (g : Bool)
  | pay2 (g : Bool)
  | pay3
  | collect (g : Bool)
  | branch
  | other
  | skip (g : Bool)
  | skip3
  | pull (g initial : Bool)
  | debit (g : Bool)
  | debit3
  | add (g : Bool)
  | add2 (g : Bool)
  | add3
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
  | .pay g => inc g (.pay2 g)
  | .pay2 g => inc g (if g then .pay3 else .collect g)
  | .pay3 => .incY (.collect true)
  | .collect g => dec (!g) (.pay g) .branch
  | .branch => .decX (.skip false) .other
  | .other => .decY (.skip true) .sink
  | .skip g => dec g (if g then .skip3 else .pull g true) .sink
  | .skip3 => .decY (.pull true true) .sink
  | .pull g first => dec g (.debit g) (if first then endPC g else .branch)
  | .debit g => dec g (if g then .debit3 else .add g) .sink
  | .debit3 => .decY (.add true) .sink
  | .add g => inc (!g) (.add2 g)
  | .add2 g => inc (!g) (if g then .pull g false else .add3)
  | .add3 => .incY (.pull false false)
  | .stop => .halt
  | .sink => .decX .sink .sink

def rate (g : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if g then rate g n+3 else rate g n+2

theorem value (g : Bool) (n : Nat) : rate g n=if g then 3*n else 2*n := by
  induction n with
  | zero => cases g <;> rfl
  | succ n ih => rw [rate,ih];split <;> omega

def config (p : PC) (g : Bool) (x y : Nat) : Config PC :=
  if g then ⟨p,y,x⟩ else ⟨p,x,y⟩

def finish (g : Bool) : Config PC := ⟨endPC g,0,0⟩
def donor (r : Nat) (g : Bool) := if r=0 then !g else g

namespace Stage

def done : Stage → Bool
  | .pair 0 0 | .move 0 0 => true
  | _ => false

theorem done_iff (a : Stage) : a.done=true ↔ a.left=0 := by
  rw [active]
  cases a with
  | pair x y | move x y => cases x <;> cases y <;> simp [done]
  | _ => simp [done]

def source : Stage → Bool → Config PC
  | .pair x y,g => ⟨.first g,x,y⟩
  | .collect r u,g => config (.collect g) g (rate g (u+1)) r
  | .move r 0,g => config (.pull g true) g (rate g r) 0
  | .move r (u+1),g =>
    let b := donor r g
    config (.pull b false) b (rate b r) (rate (!b) (u+1))

def at4 : Stage → Bool → Option (Config PC)
  | .collect 0 u,g | .move 0 (u+1),g => some (config .branch g (rate g (u+1)) 0)
  | .move (r+1) u,g => some (config (.debit g) g (rate g (r+1)-1) (rate (!g) u))
  | _,_ => none

def at5 : Stage → Bool → Option (Config PC)
  | .pair x y,g => some (Two.step program ⟨.first g,x,y⟩)
  | .collect 0 u,true | .move 0 (u+1),true => some ⟨.other,0,rate true (u+1)⟩
  | .collect 0 u,false | .move 0 (u+1),false => some ⟨.skip false,rate false u+1,0⟩
  | .move (r+1) u,true => some ⟨.debit3,rate false u,rate true r+1⟩
  | _,_ => none

/-- The rest of this pass is specified by the upcoming launch. -/
def at6 : Stage → Bool → Option (Config PC)
  | .move r 0,true => some ⟨.skip true,0,rate true r+2⟩
  | _,_ => none

def at7 : Stage → Bool → Option (Config PC)
  | .move r 0,true => some ⟨.skip3,0,rate true r+1⟩
  | _,_ => none

def pay : Stage → Bool → Option (Config PC)
  | .collect r u,g => some (config (.pay g) g (rate g u) r)
  | .move r (u+1),g =>
    let b := donor r g
    some (config (.add b) b (rate b r) (rate (!b) u))
  | _,_ => none

def pay2 : Stage → Bool → Option (Config PC)
  | .collect r u,g => some (config (.pay2 g) g (rate g u+1) r)
  | .move r (u+1),g =>
    let b := donor r g
    some (config (.add2 b) b (rate b r) (rate (!b) u+1))
  | _,_ => none

def pay3 : Stage → Bool → Option (Config PC)
  | .collect r u,true => some ⟨.pay3,r,rate true u+2⟩
  | .move r (u+1),g =>
    if donor r g then none else some ⟨.add3,rate false r,rate true u+2⟩
  | _,_ => none

def checkpoint (a : Stage) (g : Bool) (t : Nat) : Option (Config PC) :=
  if t=0 then some (a.source g)
  else if t=4 then a.at4 g
  else if t=5 then a.at5 g
  else if a.done then (if t=8 then some (finish g) else none)
  else if t=6 then a.next.at6 (a.pick g)
  else if t=7 then a.next.at7 (a.pick g)
  else if t=524 then a.next.pay (a.pick g)
  else if t=525 then a.next.pay2 (a.pick g)
  else if t=526 then a.next.pay3 (a.pick g)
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
      insertAt 6 (a.next.at6 (a.pick g))
        (insertAt 7 (a.next.at7 (a.pick g))
          (insertAt 524 (a.next.pay (a.pick g))
            (insertAt 525 (a.next.pay2 (a.pick g))
              (insertAt 526 (a.next.pay3 (a.pick g)) []))))))

inductive Chain (a : Stage) (g : Bool) : Nat → Config PC → ListStep → Prop
  | last (e : a.done=true) : Chain a g 8 (finish g) []
  | next {t q} (e : a.done=false) (time : t≤526) (active : q.pc≠.stop)
      (step : Two.step program q=a.next.source (a.pick g)) : Chain a g t q []
  | move {t q u v xs} (later : t<u) (time : u≤526) (active : q.pc≠.stop)
      (step : Two.step program q=v) (more : Chain a g u v xs) : Chain a g t q ((u,v)::xs)

private theorem positive (a : Stage) (g : Bool) :
    Chain a g 0 (a.source g) (trace a g) := by
  cases a
  case' pair x y => cases g <;> cases x <;> cases y
  case' collect r u => cases g <;> cases r
  case' move r u =>
    cases r
    case' succ i => cases i
    all_goals cases g <;> cases u
  all_goals
    repeat' first
      | exact .last rfl
      | exact .next rfl (by decide) (by intro h;contradiction) rfl
      | refine .move (by decide) (by decide) (by intro h;contradiction) rfl ?_

theorem table (a : Stage) (g : Bool) : Chain a g 0 (a.source g) (trace a g) := positive a g

end Rule30.Two.RelayRate
