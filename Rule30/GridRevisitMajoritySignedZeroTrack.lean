import Rule30.GridRevisitMajorityHigherShiftMotion

/-!
A signed program supplies a different interface from the shifted
panel. This one emits only one high cell on failure. Its western
continuation and the entire future operand stream are independent
of the comparison result.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero
open RingScan (Tape)
open Higher
open Shift (behind stock series stage Motion phase)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false

structure Contact (x : Row) (p : Int) (b : Bool) (s : Tape) : Prop where
  lead : x p=true
  side : x (p+1)=(!b)
  near : x (p+2)=true
  stored : behind x p=s

variable {x : Row} {p : Int} {b : Bool} {s : Tape} {f : Diagonal.Tape} {r t : Nat}

theorem Contact.pulse (h : Contact x p b s) :
    (step x (p+1),step x (p+2))=(false,b) := by
  rw [step,step,show p+1-1=p by omega,show p+1+1=p+2 by omega,
    show p+2-1=p+1 by omega,localRule,localRule,h.near,h.side,h.lead]
  cases b <;> rfl

theorem Contact.breaks (h : Contact x p b s) : Triple.failed x (p+2) ↔ b=true := by
  rw [Triple.failed,show p+2-1=p+1 by omega,h.pulse,h.near,Bool.true_or]
  cases b <;> decide

theorem Contact.incoming (h : Contact x p b (stock f)) :
    readAt (run x 1) p=f := Shift.serialAt h.lead h.stored

theorem Contact.motion (h : Contact x p b (stage r f)) :
    Motion (run x 1) (p+1) b r f := by
  refine ⟨?_,by rw [show p+1-1=p by omega];exact h.incoming⟩
  have e := congrArg (fun a : Diagonal.Digit => a.1 || a.2) h.pulse
  simpa only [run,show p+1+1=p+2 by omega,Bool.false_or] using e

theorem Contact.replace (h : Contact x p b (stage r f)) (c : Bool) :
    Motion (put (run x 1) (p+2) c) (p+1) c r f := by
  rw [←show p+1+1=p+2 by omega]
  exact h.motion.write (congrArg Prod.fst h.pulse) c

theorem Contact.reuse (h : Contact x p b (stage r f)) (l : 0<t) (e : t≤r) (c : Bool) :
    let q := p+1-↑t
    let y := run x (1+t)
    let z := run (put (run x 1) (p+2) c) t
    (y q,y (q+1))=(false,phase b t) ∧ (z q,z (q+1))=(false,phase c t) := by
  dsimp only
  rw [run_add]
  exact ⟨h.motion.output l e,(h.replace c).output l e⟩

end Rule30.Grid.Revisit.Majority.Signed.Zero
