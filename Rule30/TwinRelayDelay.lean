import Rule30.TwinRelayPersistent

/-!
A single diagnostic at a retimed sample can be followed for any
prescribed finite number of commands. Enlarging the observation
window changes the dates only, never the starting row.
-/
namespace Rule30.Twin.Loop
open RingScan

def slow (h k : Nat) := tick (h+k)+3*h

theorem rising (h k : Nat) : slow h k<slow h (k+1) :=
  Nat.add_lt_add_right (forward _) _

theorem increasing_slow (h k r : Nat) : slow h k≤slow h (k+r) := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => exact Nat.le_trans ih (Nat.le_of_lt (rising _ _))

theorem slow_read (x : Tape) (h k i : Nat) (hi : i<span (3*(h+k))) :
    atTime x (slow h k) i=passes x (3*k) i := by
  have e : steps (atTime x (tick (h+k))) (3*h) i=steps (passes x (3*(h+k))) (3*h) i :=
    local_steps _ _ (fun _ _ _ => clock_read _ _ _ (by omega))
  rw [slow,← following,run_eq,e,show 3*(h+k)=3*k+3*h by omega,passes_add,cancel]

def intervention (p : Script) (v b : Bool) (h k r : Nat) :=
  atTime (replace (atTime (input p v) (slow h k)) (address k) (!b))
    (slow h (k+r)-slow h k)

variable (p : Script) (v b : Bool) (h k : Nat)

theorem interval (r i : Nat) (hi : i<span (3*(h+k))) :
    intervention p v b h k r i=passes (seedAt p v k b) (3*(k+r)) i := by
  have a (j : Nat) (u : j<span (3*(h+k))) :
      replace (atTime (input p v) (slow h k)) (address k) (!b) j=
      atTime (seedAt p v k b) (slow h k) j := by
    rw [replace,slow_read _ _ _ _ u,slow_read _ _ _ _ u,seedAt,reverse_cancel,replace]
    rfl
  have same (t : Nat) :
      atTime (replace (atTime (input p v) (slow h k)) (address k) (!b)) t i=
      atTime (atTime (seedAt p v k b) (slow h k)) t i := by
    rw [run_eq _ t,run_eq _ t]
    apply local_steps
    intro j l _
    exact a j (by omega)
  rw [intervention,same,following,Nat.add_sub_of_le (increasing_slow _ _ _),
    slow_read _ _ _ _ (by unfold span at *;omega)]

theorem horizon (r : Nat) (u : r≤h) :
    intervention p v b h k r (address (k+r))=(!chosen p k b r) := by
  rw [interval _ _ _ _ _ _ _ (by unfold span address;omega)]
  exact (continuation p v k b r).bit

theorem all_times (r : Nat) :
    chosen (nandScript white) k false r≠chosen (nandScript white) k true r := by
  induction r with
  | zero => exact Bool.false_ne_true
  | succ r ih =>
    simp only [chosen,nandScript,Instruction.act,nand_action,white,nand,Bool.and_true]
    exact fun e => ih (Bool.not_inj e)

theorem sustained (r : Nat) (u : r≤h) :
    intervention (nandScript white) v false h k r (address (k+r))≠
      intervention (nandScript white) v true h k r (address (k+r)) := by
  rw [horizon _ _ _ _ _ _ u,horizon _ _ _ _ _ _ u]
  exact fun e => all_times k r (Bool.not_inj e)

end Rule30.Twin.Loop
