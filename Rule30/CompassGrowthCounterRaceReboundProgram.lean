import Rule30.CompassGrowthCounterRaceReboundCode

/-!
An ordinary two-counter table. When X is empty the program
replaces Y by floor(Y/3) until that too is empty. For positive
X a second arm drains X and consults a thirteen-phase gate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Cancel.Feedback (send)

inductive Pc where
  | enter | drain (r : Fin 13) | grow
  | beginY | debit (r : Fin 3) | credit
  | back | refill | stop
  deriving DecidableEq,Repr

def phase (i : Nat) := Cancel.Feedback.phase i
def digit (i : Nat) : Fin 3 := ⟨i%3,by omega⟩
def nextDigit (r : Fin 3) : Fin 3 := ⟨(r.val+1)%3,by omega⟩

def program : Pc → Two.Instr Pc
  | .enter => .decX (.drain 0) .beginY
  | .drain r => .decX (.drain (Cancel.Feedback.advance r)) (if send r then .stop else .grow)
  | .grow => .incX .grow
  | .beginY => .decY (.debit 1) .stop
  | .debit r => .decY (if r=2 then .credit else .debit (nextDigit r)) .back
  | .credit => .incX (.debit 0)
  | .back => .decX .refill .beginY
  | .refill => .incY .back
  | .stop => .halt

abbrev State := Two.Config Pc
abbrev single := Two.step program
abbrev done := Two.stopped program

def root (x y : Nat) : State := ⟨.enter,x,y⟩
def drain (n i y : Nat) : State := ⟨.drain (phase i),n-i,y⟩
def grow (x y : Nat) : State := ⟨.grow,x,y⟩
def beginY (m : Nat) : State := ⟨.beginY,0,m⟩
def debit (m i : Nat) : State := ⟨.debit (digit i),i/3,m-i⟩
def credit (m i : Nat) : State := ⟨.credit,i/3,m-i-1⟩
def back (m i : Nat) : State := ⟨.back,m/3-i,i⟩
def refill (m i : Nat) : State := ⟨.refill,m/3-i-1,i⟩
def halt (y : Nat) : State := ⟨.stop,0,y⟩

variable {m n i : Nat}

theorem live (s : State) : done s ↔ s.pc=.stop := by
  unfold done Two.stopped
  cases s.pc <;> simp [program]

theorem goY (m : Nat) : single (root 0 m)=beginY m := rfl

theorem goX (n y : Nat) : single (root (n+1) y)=drain n 0 y := by
  simp [single,root,program,Two.step,drain];rfl

theorem paidX (l : i<n) (y : Nat) : single (drain n i y)=drain n (i+1) y := by
  simp [single,Two.step,program,drain,phase,Nat.sub_ne_zero_of_lt l,Nat.sub_sub,Cancel.Feedback.next]

theorem stopX (l : send (phase n)=true) (y : Nat) : single (drain n n y)=halt y := by
  simp [single,Two.step,drain,program,l,halt]

theorem growX (l : send (phase n)=false) (y : Nat) : single (drain n n y)=grow 0 y := by
  simp [single,Two.step,drain,program,l,grow]

theorem activeX (x y : Nat) : single (grow x y)=grow (x+1) y := rfl

theorem stopY : single (beginY 0)=halt 0 := rfl

theorem firstY (h : 0<m) : single (beginY m)=debit m 1 := by
  simp [single,Two.step,program,beginY,debit,Nat.ne_of_gt h];rfl

theorem give (l : i<m) (b : digit i=2) : single (debit m i)=credit m i := by
  simp [single,Two.step,program,debit,credit,b,Nat.sub_ne_zero_of_lt l]

theorem earned (m : Nat) (b : digit i=2) :
    single (credit m i)=debit m (i+1) := by
  have g : i%3=2 := congrArg Fin.val b
  have e : digit (i+1)=0 := by apply Fin.ext;dsimp [digit];omega
  simp [single,Two.step,program,credit,debit,e,Nat.sub_sub]
  omega

theorem skip (l : i<m) (b : digit i≠2) : single (debit m i)=debit m (i+1) := by
  have g : i%3≠2 := fun h => b (Fin.ext h)
  have e : nextDigit (digit i)=digit (i+1) := by apply Fin.ext;dsimp [nextDigit,digit];omega
  simp [single,Two.step,program,debit,b,Nat.sub_ne_zero_of_lt l,Nat.sub_sub,e]
  omega

theorem turn (m : Nat) : single (debit m m)=back m 0 := by
  simp [single,Two.step,program,debit,back]

theorem paid (l : i<m/3) : single (back m i)=refill m i := by
  simp [single,Two.step,program,back,refill,Nat.sub_ne_zero_of_lt l]

theorem filled (m i : Nat) : single (refill m i)=back m (i+1) := by
  simp [single,Two.step,program,back,refill,Nat.sub_sub]

theorem again (m : Nat) : single (back m (m/3))=beginY (m/3) := by
  simp [single,Two.step,program,back,beginY]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
