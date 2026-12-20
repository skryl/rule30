import Rule30.BobbinLogicReturnSubstRampSelect

/-! The first zero phase is optional. Starting at phase four on an
alphabet of zero and one gives the same arbitrary dispatch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
open Action (act below)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def active (k : Nat) := wait k ++ [4,3,3,0,4,1,1,0]
def block (f : Bool → Tape) := expand [0] [1] (bank f)

theorem enter (w : Word) : send 0 (binary w)=⟨0,expand [0] [1] w⟩ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i
    · change send 0 (0::binary w)=_
      rw [send.cons,show next 0 0=0 from rfl,ih];rfl
    change send 0 (2::binary w)=_
    rw [send.cons,show next 0 2=0 from rfl,ih];rfl

theorem openAt (k : Nat) : history k=0::active k := by
  simp only [history,path,stem,finish,active,List.append_assoc,List.cons_append,List.nil_append]

theorem span (k : Nat) : (active k).length=3*k+8 := by
  have e := duration_history k
  rw [openAt,List.length_cons] at e
  omega

theorem fire {k : Nat} {b : Bool} (e : k%5=label b) (f : Bool → Tape) :
    Sends (active k) (block f) (active k) (f b) := by
  obtain ⟨x,y⟩ := choose e f
  rw [openAt,act,enter] at x
  rw [openAt,below,enter] at y
  exact ⟨(List.cons.inj x).2,y⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ramp
