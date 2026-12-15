import Rule30.CompassGrowthCounterRaceDivision

/-!
The table itself uses only ordinary DEC X, DEC Y, INC X, INC Y
and halt. It consumes one base-13 digit on each complete pass.
The first pass tests the input Y. Later passes test the rebuilt
quotient in Y after transferring all of X back into Y.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
open Beacon (Control Task small)

inductive Label (p : Nat) where
  | check (i : Fin (p+1))
  | first | down (r : Fin 13) | upX | reload | upY
  | bonus | stop | grow (q : Control)
  deriving DecidableEq, Repr

def grow {p : Nat} : Two.Instr Control → Two.Instr (Label p)
  | .incX q => .incX (.grow q)
  | .incY q => .incY (.grow q)
  | .decX n z => .decX (.grow n) (.grow z)
  | .decY n z => .decY (.grow n) (.grow z)
  | .halt => .halt



def program (p : Nat) : Label p → Two.Instr (Label p)
  | .check i => .decX (if i.val=p then .stop else .check (idx p (i.val+1)))
      (if i.val=p then .first else .stop)
  | .first => .decY (.down (phase 1)) .bonus
  | .down r => .decY (if (r.val+1)%13=0 then .upX else .down (advance r))
      (if hit r then .stop else .reload)
  | .upX => .incX (.down (phase 0))
  | .reload => .decX .upY .first
  | .upY => .incY .reload
  | .bonus => .incX (.grow (small 0).toControl)
  | .stop => .halt
  | .grow q => grow (Beacon.table q)

abbrev State (p : Nat) := Two.Config (Label p)
def test (p i x y : Nat) : State p := ⟨.check (idx p i),x,y⟩
def drain (p y i : Nat) : State p := ⟨if i=0 then .first else .down (phase i),i/13,y-i⟩
def extra (p y i : Nat) : State p := ⟨.upX,i/13,y-(i+1)⟩
def back (p q i : Nat) : State p := ⟨.reload,q-i,i⟩
def give (p q i : Nat) : State p := ⟨.upY,q-(i+1),i⟩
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

theorem give_step (q i : Nat) :
    Two.step (program p) (give p q i)=back p q (i+1) := rfl

theorem down_step (y i : Nat) (a : i≤y) :
    Two.step (program p) (drain p y i)=
      if i=y then (if i=0 then bonus p else
        if hit (phase i) then done p (i/13) 0 else back p (i/13) 0)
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

theorem back_step (q i : Nat) (a : i≤q) :
    Two.step (program p) (back p q i)=if i=q then drain p q 0 else give p q i := by
  simp only [Two.step,back,program]
  by_cases e : i=q
  · subst i
    rw [Nat.sub_self,if_pos rfl,if_pos rfl];rfl
  rw [if_neg (by omega),if_neg e,Nat.sub_sub];rfl

def branchX (i x y : Nat) (z : Row) : State p :=
  if z 13 then (if step z 7 then drain p y 0 else done p 0 y)
  else if step z 7 then done p (x-1) y else test p (i+1) (x-1) y

variable {p x y i : Nat}

theorem chooseX (a : i≤p) (b : i≤x) :
    Two.step (program p) (test p i (x-i) y)=
      branchX p i (x-i) y (run (board p x (plan y)) (meet i)) := by
  have f := compareRead (plan y) a b
  have v : (idx p i).val=i := Nat.min_eq_left a
  rw [branchX,f.1,f.2.1]
  simp only [Two.step,test,program,v]
  by_cases e : i=x
  · subst i
    simp [drain,done]
    split <;> rfl
  simp [e,done,show x-i≠0 by omega]
  split <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
