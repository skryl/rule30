import Rule30.TrackSpoolQuotientFieldForkOutside
import Rule30.TrackSpoolQuotientFieldLink

/-!
The second instruction either ignores its fresh data bit or copies it.
The mode is the preceding emitted cell. Its one-site intervention changes
which instruction is executed, including the effect on the physical alarm.
-/
namespace Rule30.TrackSpool.Quotient.Field.Fork
open LampStop.Octave (Op)
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter.Dock (date)

def copy (q b : Bool) := if q then b else false
def plan (a b : Bool) : Program := [(Bool.xor,a),(copy,b)]
def test (w : Tape) (a b : Bool) := board 0 (Link.script w) (plan a b)
def mode (w : Tape) (a : Bool) := Divide.flag w ^^ a
def startAt (w : Tape) := age (Link.script w).length
def clock (w : Tape) := delay (Link.script w).length 2
def variant (w : Tape) (a b : Bool) :=
  trial (run (test w a b) (startAt w)) (port (clock w) 2)

theorem count (w : Tape) : result 0 (Link.script w)=Divide.flag w := Divide.computed w

theorem outputs (w : Tape) (a b : Bool) :
    let x := test w a b
    let t := startAt w
    let j := port (clock w) 2
    let i := port (clock w) 1
    run x t j=Divide.flag w ∧ run x t (j-19)=a ∧
    run x (t+emit) (point j)=mode w a ∧
    run x (t+period) i=mode w a ∧ run x (t+period) (i-19)=b ∧
    run x (t+period+emit) (point i)=copy (mode w a) b := by
  have m := values 0 (Link.script w) [] [(copy,b)] Bool.xor a
  have n := values 0 (Link.script w) [(Bool.xor,a)] [] copy b
  dsimp only [List.length_cons,List.length_nil,List.nil_append,List.cons_append] at m n
  rw [count,eval] at m
  rw [count,eval,eval] at n
  rw [show ticks 0=0 by rfl,Nat.add_zero] at m
  rw [show ticks 1=period by rfl] at n
  obtain ⟨c,d,f,_⟩ := m
  obtain ⟨e,h,v,_⟩ := n
  rw [c,d] at f
  rw [e,h] at v
  exact ⟨c,d,f,e,h,v⟩

theorem chooses (w : Tape) (a b : Bool) (s : Nat) :
    detector.fires (run (test w a b) s) ↔
      s=date (clock w) ∧ mode w a=true ∧ b=true := by
  rw [test,fires,count,plan,eval,eval,eval]
  exact and_congr_right fun _ => (by
    change copy (mode w a) b=true ↔ mode w a=true ∧ b=true
    cases mode w a <;> cases b <;> decide)

theorem flipped (w : Tape) (a b : Bool) (s : Nat) :
    detector.fires (run (variant w a b) s) ↔
      s+(startAt w+emit)=date (clock w) ∧ mode w a=false ∧ b=true := by
  have y := toggled (u:=[]) (v:=[(copy,b)]) (g:=Bool.xor) (b:=a)
    (start 0 (Link.script w) (plan a b)) rfl s
  rw [count,eval,eval,eval] at y
  dsimp only [List.length_cons,List.length_nil,List.nil_append] at y
  have init (x:Row) : run x 0=x := rfl
  simp only [show ticks 0=0 by rfl,init,Nat.add_zero,show (plan a b).length=2 by rfl] at y
  change detector.fires (run (variant w a b) s) ↔
      s+(startAt w+emit)=date (clock w) ∧ copy (!(mode w a)) b=true at y
  rw [y]
  exact and_congr_right fun _ => (by cases mode w a <;> cases b <;> decide)

end Rule30.TrackSpool.Quotient.Field.Fork
