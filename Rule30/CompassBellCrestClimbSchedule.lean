import Rule30.CompassBellCrestClimbBound

/-!
Only input positions, the phase of each initial one, and
the two operand counts per record enter the schedule. No
search for a first mismatching digit is performed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Plan (Target)
open Dial (Stream Quiet)
open Aligned (roots Before First frame)

def current (w : Word) := frame target (target.start w)
def Ready (w : Word) := Before target (target.start w)

def route (w : Word) : Nat → Stream
  | 0 => direct (original w)
  | d+1 => if (start w).val%7=0 then comparisons (record w) d
    else if d=0 then direct (hits (start w) (line w)) else [(false,false)]

theorem occupied (w : Word) (d : Nat) : 0<(route w d).length := by
  cases d with
  | zero => rw [route,directSize];omega
  | succ d =>
    rw [route]
    split
    · rw [size];omega
    split
    · rw [directSize];omega
    decide

variable {w : Word} {d : Nat}

theorem stay (g : (start w).val%7=0) (h : Ready w (d+1)) :
    Carries (current w (d+1)) (values (record w) d) := by
  induction d with
  | zero =>
    rw [record,starts];exact next w g
  | succ d ih =>
    specialize ih (fun j l => h j (by omega))
    have t := h (d+1) (by omega)
    rw [show current w (d+1+1)=target.advance (current w (d+1)) from Aligned.more ..,
      ←later _ d ((tests ih).2.mp t)]
    exact carry ih t

theorem consumed (g : (start w).val%7≠0) (d : Nat) : Spent (current w (d+2)) := by
  induction d with
  | zero =>
    rw [show current w (0+2)=target.advance (current w 1) from Aligned.more ..]
    exact spent (first w) g
  | succ d ih =>
    rw [show current w (d+1+2)=target.advance (current w (d+2)) from Aligned.more ..]
    exact (empty ih).2

theorem validLine (h : Ready w d) : Correct (current w d) (route w d) := by
  cases d with
  | zero =>
    rw [route,←begin];exact correct _
  | succ d =>
    rw [route]
    split
    · rename_i g
      have t := tests (stay g h)
      rw [Correct,size,t.1,values,List.length_map,quiet,t.2]
      exact ⟨rfl,Iff.rfl⟩
    rename_i g
    cases d with
    | zero =>
      rw [if_pos rfl,←rootsOf (first w)]
      exact correct _
    | succ d =>
      rw [if_neg (by omega)]
      exact gone (consumed g d)

theorem bound (h : First target (target.start w) d) : d<depth w+1 := by
  have l : 0<depth w := by unfold depth;omega
  by_cases b : d<depth w+1
  · exact b
  apply False.elim
  apply ((validLine (w:=w) (d:=d) h.1).2.mp _) h.2
  cases d with
  | zero => omega
  | succ d =>
    rw [route]
    split
    · exact high w (by omega)
    rw [if_neg (by omega)];simp [Quiet]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
