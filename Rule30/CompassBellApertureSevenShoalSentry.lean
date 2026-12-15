import Rule30.CompassBellApertureSevenShoalCycle
import Rule30.WatchHeadSentryReturn

/-!
The entire unedited Queue copy mission on the very same physical row
as the stationary detector and the binary scanner. The supplied prefix
of commands is empty on both branches.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (Fires)
open Tag (Bits)

variable {v : Bits} {cs : List Nat} {x : Nat} {h r : Nat → Nat}

theorem Path.early (p : Path v (launch cs x) h r) (j : Nat)
    (z : Quiet (launch cs x) (elapsed cs (3*j)+27)) :
    ∃ t,elapsed cs (3*j)≤t ∧ t<elapsed cs (3*j)+27 ∧
      v.length≤r t ∧ h t+(states v (h t)).tape.length≤r t ∧ h t+2^t≤r t ∧
      Fires (machine control) false (states v (r t)) ∧ ¬mark v (r t) := by
  obtain ⟨t,l,u,g⟩ := recurring (cs:=cs) (x:=x) (j:=3*j) (fun i m => z i (by omega))
  obtain ⟨a,b,c,d,_⟩ := p.issue t g
  have e : run (launch cs x) t 1=false := by
    rw [requestAt,Bool.and_eq_true,Bool.not_eq_true'] at g
    exact Bool.eq_false_iff.mpr fun y => z t u ((Watched.alarm_iff _).mpr ⟨g.1,y⟩)
  rw [e] at d
  exact ⟨t,l,u,a,b,c,d,fun q => Bool.false_ne_true (d.mark.mp q)⟩

namespace Contact
open Rotor.Front.Pair.Compass.Queue.Tower

def word (b : Bool) := Sentry.pack (Sentry.fuel b)
def budget (b : Bool) := (extent [] (word b)).log2+1
def tape (b : Bool) := input (budget b) [] (word b)

open Rotor.Front.Pair.Compass.Queue.Tower

theorem legal (b : Bool) : Legal (budget b) [] (word b) :=
  ⟨rfl,Nat.le_of_lt Nat.lt_log2_self⟩

theorem row (b : Bool) : (Sentry.board b).x=launch [] (word b) := Sentry.placed b

theorem wait (b : Bool) : Quiet (Sentry.board b).x 25310 := by
  cases b
  · intro i _ a;exact Sentry.verdicts.2 ⟨i,a⟩
  exact Sentry.verdicts.1.2

def Probes (v : Bits) (h r : Nat → Nat) :=
  ∀ j<843,∃ t,30*j≤t ∧ t<30*j+27 ∧
    v.length≤r t ∧ h t+(states v (h t)).tape.length≤r t ∧ h t+2^t≤r t ∧
    Fires (machine control) false (states v (r t)) ∧ ¬mark v (r t)

theorem tested {b : Bool} (p : Path v (Sentry.board b).x h r) : Probes v h r := by
  have q := wait b
  rw [row] at p q
  intro j l
  have e : elapsed [] (3*j)=30*j := by simp [elapsed,plan];omega
  have a := p.early j (fun i m => q i (by omega))
  rw [e] at a
  exact a

theorem coupled (b : Bool) :
    ∃ h r,Path (tape b) (Sentry.board b).x h r ∧ Probes (tape b) h r ∧
      readAt (tape b) (h 3136) 3180=(!b) ∧ readAt (tape b) (h 17233) 29=b ∧
      (reaches (tape b) ↔ Halts CTS.next Sentry.target.marked (CTS.next (Sentry.initial b))) ∧
      (if b then First (tape b) (r 25310) else ¬reaches (tape b)) := by
  obtain ⟨h,r,p⟩ := (legal b).path
  rw [←row b] at p
  change Path (tape b) (Sentry.board b).x h r at p
  refine ⟨h,r,p,tested p,?_,?_,p.correct.trans (Sentry.unedited b).2.1,?_⟩
  · rw [p.exact];exact Sentry.sender b
  · rw [p.exact];exact Sentry.delivery b
  cases b
  · exact mt p.correct.mp Sentry.verdicts.2
  exact p.impulse Sentry.verdicts.1

end Contact
end Rule30.Watched.Control.Seven.Edge.Shoal
