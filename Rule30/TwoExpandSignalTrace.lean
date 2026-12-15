import Rule30.TwoExpandSignalEnd

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

abbrev Scripted := List Mode

def preload : Scripted → Tape
  | [] => finish
  | a::r => (cmd a).load (preload r)

def peek : Scripted → Mode
  | [] => .hold
  | a::_ => a

def Hit : Scripted → Bool → Nat → Prop
  | [],_,_ => False
  | a::r,b,t =>
    (t=0 ∧ a=.flip ∧ peek r=.hold ∧ b=true) ∨
    ∃ i, t=(cmd a).ticks+i ∧ Hit r ((cmd a).act b) i

theorem two (r : Scripted) :
    ∃ a y, preload r=(cmd (peek r)).load ((cmd a).load y) := by
  match r with
  | [] => exact ⟨.hold,destination,rfl⟩
  | [_] => exact ⟨.hold,(cmd .hold).load destination,rfl⟩
  | _::a::r => exact ⟨a,preload r,rfl⟩

theorem trace (r : Scripted) (u : Live x 0 b (preload r)) (t : Nat) :
    alarm.fires (run x t) ↔ Hit r b t := by
  induction r generalizing x b t with
  | nil => rw [Hit];exact iff_false_intro (finished u t)
  | cons a r ih =>
    rw [Hit]
    by_cases l : t<(cmd a).ticks
    · obtain ⟨d,y,h⟩ := two r
      rw [preload,h] at u
      rw [pulse (a:=a) (d:=peek r) (c:=d) (y:=y) u t l]
      exact (or_iff_left (by rintro ⟨i,e,_⟩;omega)).symm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    have q : 0<(cmd a).ticks := by cases a <;> decide
    rw [run_add,ih (Live.next (c:=cmd a) (y:=preload r) u),
      or_iff_right (by rintro ⟨e,_⟩;omega)]
    simp

def copies (a : Mode) (k : Nat) (r : Scripted) := List.replicate k a ++ r

theorem grow (a : Mode) (k : Nat) (r : Scripted) :
    copies a (k+1) r=a::copies a k r := by simp [copies,List.replicate_succ]

def turnBit (k : Nat) (b : Bool) := if k%2=0 then b else !b

theorem alternate (k : Nat) (b : Bool) : turnBit k (!b)=turnBit (k+1) b := by
  simp only [turnBit]
  split <;> split <;> first | omega | simp

theorem waits (r : Scripted) (k t : Nat) :
    Hit (copies .hold k r) b t ↔ ∃ i, t=179*k+i ∧ Hit r b i := by
  induction k generalizing t with
  | zero => simp [copies]
  | succ k ih =>
    have e : (cmd .hold).act b=b := Gate.holds _
    rw [grow,Hit,e,or_iff_right (by simp),show (cmd .hold).ticks=179 from rfl]
    constructor
    · rintro ⟨j,u,v⟩
      obtain ⟨i,q,h⟩ := (ih j).mp v
      exact ⟨i,by omega,h⟩
    rintro ⟨i,w,h⟩
    exact ⟨179*k+i,by omega,(ih _).mpr ⟨i,rfl,h⟩⟩

end Rule30.Two.Expand.Signal
