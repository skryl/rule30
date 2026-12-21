import Rule30.GridRevisitMajorityHigherShiftTrack

/-!
After either first transition the normal alternating rhythm resumes.
The two possible phases deliver opposite register bits to the same
instruction stream at the same time. Each prior normal beat is live.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift
open Diagonal.Packets (readAt)
open LampStop.Borrow (later localStep)
open HiddenTile.Relay (put)
set_option Elab.async false

def phase (b : Bool) (u : Nat) := b ^^ Triple.odd u

structure Motion (x : Row) (j : Int) (b : Bool) (r : Nat) (f : Diagonal.Tape) : Prop where
  live : (x j || x (j+1))=b
  incoming : readAt x (j-1)=series r f

variable {x : Row} {p j : Int} {b : Bool} {f : Diagonal.Tape} {r t : Nat}

theorem even (b : Bool) (e : r%2=0) : phase b r=b := by simp [phase,Triple.odd,e]

theorem more (b : Bool) (t : Nat) : phase b (t+1)=(!phase b t) := by
  by_cases e : t%2=1
  · simp [phase,Triple.odd,e,show (t+1)%2=0 by omega]
  simp [phase,Triple.odd,e,show (t+1)%2=1 by omega]

theorem Entry.motion (h : Entry x p b (stage r f)) :
    Motion (run x 1) (p+1) b r f := by
  have z := h.pulse
  refine ⟨?_,by rw [show p+1-1=p by omega];exact h.serial⟩
  have e := congrArg (fun q : Diagonal.Digit => q.1 || q.2) z
  simpa only [run,show p+1+1=p+2 by omega,Bool.or_self] using e

theorem Motion.follows (h : Motion x j b r f) (l : t<r) :
    readAt x (j+1) (t+1)=(false,!((readAt x (j+1) t).1 || (readAt x (j+1) t).2)) := by
  rw [localStep,h.incoming,series,if_pos l]
  generalize readAt x (j+1) t=q
  rcases q with ⟨a,c⟩
  cases a <;> cases c <;> decide

theorem Motion.normal (h : Motion x j b r f) (l : t<r) :
    ¬Triple.failed (run x t) (j-↑t) := by
  have z := h.follows l
  rw [Triple.failed]
  rw [readAt,readAt,
    show j+1-↑(t+1:Nat)-1=j-↑t-1 by omega,
    show j+1-↑(t+1:Nat)=j-↑t by omega,
    show j+1-↑t-1=j-↑t by omega,
    show j+1-↑t=j-↑t+1 by omega] at z
  exact fun e => e z

theorem Motion.state (h : Motion x j b r f) (l : 0<t) (e : t≤r) :
    readAt x (j+1) t=(false,phase b t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [h.follows (by omega),more]
    cases t with
    | zero =>
      simp only [readAt,run,Int.natCast_zero,Int.sub_zero,show j+1-1=j by omega,h.live]
      rw [even _ rfl]
    | succ t =>
      rw [ih (by omega) (by omega)]
      simp

theorem Motion.output (h : Motion x j b r f) (l : 0<t) (e : t≤r) :
    (run x t (j-↑t),run x t (j-↑t+1))=(false,phase b t) := by
  have z := h.state l e
  rw [readAt,show j+1-↑t-1=j-↑t by omega,show j+1-↑t=j-↑t+1 by omega] at z
  exact z

theorem Motion.cut (h : Motion x j b r f) (e : t≤r) :
    Motion (run x t) (j-↑t) (phase b t) (r-t) f := by
  constructor
  · by_cases l : t=0
    · subst t
      simpa [even _ (show 0%2=0 from rfl),run] using h.live
    have a := congrArg (fun q : Diagonal.Digit => q.1 || q.2) (h.output (by omega) e)
    simpa using a
  funext u
  rw [show j-↑t-1=j-1-↑t by omega,later,h.incoming,series,series]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega),show t+u-r=u-(r-t) by omega]

theorem Motion.write (h : Motion x j b r f) (g : x j=false) (a : Bool) :
    Motion (put x (j+1) a) j a r f := by
  refine ⟨by simp [put,g,show j≠j+1 by omega],?_⟩
  have eq (i : Int) (t : Nat) (l : i+t<j) :
      run (put x (j+1) a) t i=run x t i := by
    apply light_cone
    intro w _ u
    rw [put,if_neg (by omega)]
  funext t
  rw [←h.incoming,readAt,readAt,eq _ _ (by omega),eq _ _ (by omega)]

end Rule30.Grid.Revisit.Majority.Higher.Shift
