import Rule30.CouplerStripeSelectBankSchedule

/-! Add a delay to the incoming address by moving its single
site two cells east for each additional tick. The remainder of
the layout is computed before the address is supplied. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
open Gate (Op)

def closed (ys : List Op) : Row :=
  fun j => if j<Gate.size ys then Gate.tape ys j else false

def lead (ys : List Op) (d : Nat) := Code.rewind (closed ys) (Gate.size ys) d

def start (ys : List Op) (d : Nat) := Gate.size ys+2*↑d

def raw (ys : List Op) (d : Nat) (b : Bool) : Row := fun j =>
  if j<start ys d then lead ys d j else
    if j=start ys d then b else decide (j=start ys d+1)

theorem boundary (ys : List Op) : Shared (Gate.size ys) (closed ys) blanks := by
  intro j l
  rw [closed,if_neg (by omega)]
  rfl

theorem rawCommand (ys : List Op) (d : Nat) (b : Bool) :
    Command (raw ys d b) (start ys d) b := by
  rw [Command,raw,if_neg (by omega),if_pos rfl,
    raw,if_neg (by omega),if_neg (by omega),decide_eq_true rfl]
  exact ⟨rfl,rfl⟩

theorem rawBefore (ys : List Op) (d : Nat) (b : Bool) (t : Nat) (j : Int)
    (u : 0≤j) (l : j+2*↑t<start ys d) :
    right (raw ys d b) t j=right (lead ys d) t j := by
  exact Code.cone (i:=start ys d) (fun _ _ c => if_pos c) _ _ u l

theorem free (ys : List Op) (d : Nat) (b : Bool) (t : Nat) (j : Int)
    (u : Gate.size ys≤j) (l : j+2*↑t<start ys d) :
    right (raw ys d b) t j=false := by
  have e := Gate.positive ys
  rw [rawBefore _ _ _ _ _ (by omega) l,lead,(Code.still (boundary ys) d).after _ _ u,
    Select.fixed]
  rfl

theorem carry (ys : List Op) (d : Nat) (b : Bool) (t : Nat) (l : t≤d) :
    Command (right (raw ys d b) t) (start ys d-2*↑t) b := by
  induction t with
  | zero => simpa using rawCommand ys d b
  | succ t ih =>
    obtain ⟨h,g⟩ := ih (by omega)
    let j := start ys d-2*↑t
    have a := free ys d b t (j-2) (by unfold j start;omega) (by unfold j;omega)
    have c := free ys d b t (j-1) (by unfold j start;omega) (by unfold j;omega)
    rw [show start ys d-2*↑(t+1:Nat)=j-2 by unfold j;omega,Command,
      show j-2+1=j-1 by omega,Switch.Register.advance,Switch.Register.advance,
      show j-2+1=j-1 by omega,show j-1+1=j by omega,
      show j-2+2=j by omega,show j-1+2=j+1 by omega,a,c]
    unfold j
    simp [h,g]

theorem prepared (ys : List Op) (d : Nat) (b : Bool) :
    Gate.Has (right (raw ys d b) d) ys b := by
  constructor
  · intro j u v
    rw [rawBefore _ _ _ _ _ u (by unfold start;omega),lead,
      Code.restore (boundary ys),closed,if_pos v]
  simpa [start] using carry ys d b d (Nat.le_refl _)

end Rule30.WriteChain.Select.Bank
