import Rule30.CompassGrowthCounterRaceSumDebit

/-!
The zero exit of a nonempty X transfer chooses a short string
of INC Y or DEC Y instructions. Both operations belong to the
ordinary two-counter table. No instruction knows the magnitude
of the registers or the list of installed contacts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
open Beacon (Control Task small)

inductive Label (p : Nat) where
  | check (i : Fin (p+1))
  | first | down (r : Fin 13) | upX
  | boot (s : Fin 13) | reload (s r : Fin 13) | upY (s r : Fin 13)
  | tune (borrow : Bool) (remaining : Fin 13)
  | bonus | stop | grow (q : Control)
  deriving DecidableEq, Repr

def grow {p : Nat} : Two.Instr Control → Two.Instr (Label p)
  | .incX q => .incX (.grow q)
  | .incY q => .incY (.grow q)
  | .decX n z => .decX (.grow n) (.grow z)
  | .decY n z => .decY (.grow n) (.grow z)
  | .halt => .halt

def sign (s r : Fin 13) := decide (overflow s r)
def count (s r : Fin 13) := if overflow s r then 13-s.val else s.val
def adjustPC {p : Nat} (b : Bool) (n : Nat) : Label p :=
  if n=0 then .first else .tune b (idx 12 (n-1))
def effect (s : Fin 13) (q i : Nat) := if overflow s (phase q) then q-i else q+i
def width (y : Nat) := count (phase y) (phase (y/13))
def borrow (y : Nat) := sign (phase y) (phase (y/13))

def program (p : Nat) : Label p → Two.Instr (Label p)
  | .check i => .decX (if i.val=p then .stop else .check (idx p (i.val+1)))
      (if i.val=p then .first else .stop)
  | .first => .decY (.down (phase 1)) .bonus
  | .down r => .decY (if (r.val+1)%13=0 then .upX else .down (Feedback.advance r))
      (if hit r then .stop else .boot r)
  | .upX => .incX (.down (phase 0))
  | .boot s => .decX (.upY s (phase 0)) .bonus
  | .reload s r => .decX (.upY s r) (adjustPC (sign s r) (count s r))
  | .upY s r => .incY (.reload s (Feedback.advance r))
  | .tune b u => if b then .decY (adjustPC b u.val) .stop else .incY (adjustPC b u.val)
  | .bonus => .incX (.grow (small 0).toControl)
  | .stop => .halt
  | .grow q => grow (Beacon.table q)

abbrev State (p : Nat) := Two.Config (Label p)
def test (p i x y : Nat) : State p := ⟨.check (idx p i),x,y⟩
def drain (p y i : Nat) : State p := ⟨if i=0 then .first else .down (phase i),i/13,y-i⟩
def extra (p y i : Nat) : State p := ⟨.upX,i/13,y-(i+1)⟩
def back (p y i : Nat) : State p :=
  ⟨if i=0 then .boot (phase y) else .reload (phase y) (phase i),y/13-i,i⟩
def give (p y i : Nat) : State p := ⟨.upY (phase y) (phase i),y/13-(i+1),i⟩
def tune (p y i : Nat) : State p :=
  ⟨adjustPC (borrow y) (width y-i),0,effect (phase y) (y/13) i⟩
def done (p x y : Nat) : State p := ⟨.stop,x,y⟩
def bonus (p : Nat) : State p := ⟨.bonus,0,0⟩
def late (p : Nat) (s : Task) : State p := ⟨.grow s.report.pc,s.report.x,s.report.y⟩

variable (p : Nat)

theorem late_step (s : Task) : Two.step (program p) (late p s)=late p s.onward := by
  simp only [late,←s.step,Two.step,program]
  cases Beacon.table s.report.pc <;> simp only [grow] <;> try split <;> rfl

theorem live (s : Task) : ¬Two.stopped (program p) (late p s) := by
  have e := s.live
  rw [Two.stopped] at *
  rw [late]
  change grow (p:=p) (Beacon.table s.report.pc)≠Two.Instr.halt
  cases f : Beacon.table s.report.pc <;> simp [grow]
  exact e f

theorem afterBonus : Two.step (program p) (bonus p)=late p (small 1) := rfl


theorem extra_step (y i : Nat) (h : (i+1)%13=0) :
    Two.step (program p) (extra p y i)=drain p y (i+1) := by
  have g : phase (i+1)=phase 0 := Fin.ext h
  simp [extra,Two.step,program,drain,g]
  omega

theorem down_step (y i : Nat) (a : i≤y) :
    Two.step (program p) (drain p y i)=
      if i=y then (if i=0 then bonus p else
        if hit (phase i) then done p (i/13) 0 else back p i 0)
      else if (i+1)%13=0 then extra p y i else drain p y (i+1) := by
  by_cases e : i=0
  · subst i
    cases y with
    | zero => rfl
    | succ y => rfl
  simp only [Two.step,drain,if_neg e,program]
  by_cases q : i=y
  · subst i
    rw [Nat.sub_self,if_pos rfl,if_pos rfl]
    split <;> rfl
  rw [if_neg (by omega),if_neg q,if_neg (show i+1≠0 by omega),
    show ((phase i).val+1)%13=(i+1)%13 by dsimp [phase];omega]
  by_cases h : (i+1)%13=0
  · rw [if_pos h,if_pos h,extra,Nat.sub_sub]
  rw [if_neg h,if_neg h,←next,show (i+1)/13=i/13 by omega,Nat.sub_sub]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
