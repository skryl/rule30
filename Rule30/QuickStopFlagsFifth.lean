import Rule30.QuickStopFifthPeriods
import Rule30.QuickStopFlagsResult

/-! A generated head breaks the period at site 5. The comparison
of the last two blocks records all earlier decisions and is
automatically updated even after a positive result. -/
namespace Rule30.Quick.Stop.Flags
open Rotor.Front.Pair.Compass.Queue.Flare
open Grove (input program target home stepAt base)

variable {d i : Nat} {w : Tape}

theorem exact (h : w.length=2^d) :
    (¬Fifth.recovers (code.row (input d w)) ↔ Halts CTS.next target.marked (home (input d w))) ∧
    (¬Fifth.cyclic (code.row (input d w)) ↔ Halts CTS.next target.marked (home (input d w))) ∧
    ((∃ t,Fifth.mark (code.row (input d w)) t) ↔ Halts CTS.next target.marked (home (input d w))) := by
  rw [←certificate h,encoded h]
  exact Fifth.exact_stop (active d w) (spaced _)

theorem record (h : w.length=2^d) (k : Nat) :
    Fifth.changed (start d w) (2*k) ↔ ∃ j,j≤k ∧ target.marked (source d w (stepAt j)) := by
  have e := earlier h (k+1)
  have f : line d w (2*(k+1))=false := by
    simp [line,pulse,show 2*(k+1)%2=0 by omega]
  rw [memory,f,Bool.or_false,show 2*(k+1)=2*k+2 by omega] at e
  rw [Fifth.latch (active d w) (spaced _),e]
  exact exists_congr (fun j => and_congr_left (fun _ => by omega))

def missAt (d i : Nat) := 22*(base d+i)+19

theorem signal (f : Leading w i) (d : Nat) :
    let x := start d w
    let t := missAt d i
    (∀ j<t,run x j 5=Fifth.idle j) ∧ Fifth.loss x t ∧ Fifth.mark x t ∧
    (∀ j<t,¬Fifth.mark x j) ∧
    ∀ u,t≤u → ∃ a,a<21 ∧ run x (u+a) 5≠run x (u+a+11) 5 := by
  have y := first_pulse f d
  have g := active d w
  dsimp only
  rw [show missAt d i=11*trial d i+8 by unfold missAt trial;omega]
  exact ⟨fun _ l => Fifth.through g y l,(Fifth.detect g y (by unfold trial;omega)).1,
    (Fifth.word g y).1,(Fifth.word g y).2,fun _ l => Fifth.irreversible g (spaced _) y.1 l⟩

theorem durable (f : Leading w i) (d : Nat) (r : Nat) (a : 0<r)
    (h : ∃ n,∀ t,n≤t → run (start d w) t 5=run (start d w) (t+r) 5) :
    22≤r ∧ r%11=0 :=
  Fifth.lower (active d w) (spaced _) (first_pulse f d).1 a h

theorem running (d : Nat) (off : ∀ j : Nat,w[j]?≠some true) (t : Nat) :
    run (start d w) t 5=Fifth.idle t := by
  apply Fifth.quiet (active d w)
  intro k _
  apply Bool.eq_false_iff.mpr
  intro y
  obtain ⟨j,u,_⟩ := (selected _ _ _).mp y
  exact off _ u

theorem origin (d : Nat) (w : Tape) (k : Nat) :
    line d w (trial d k)=bit w k := by
  rw [←(active d w).operand,show 11*trial d k+3=22*(base d+k)+14 by unfold trial;omega,
    literal]

end Rule30.Quick.Stop.Flags
