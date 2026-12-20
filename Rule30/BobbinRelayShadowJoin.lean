import Rule30.BobbinRelayShadowControl

/-!
The same literal landing site at tick four governs the complete later
scan of every trailing program. The finite calculation covers all
eight choices of a,b and the possible replacement v.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Control
open RingScan Carry
set_option Elab.async false

def joins (x : Tape) (v : Bool) :=
  ∀ j : Fin 5, state (passes x j.val) 30 = if j.val=4 then key v else cold

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem finite (a b v : Bool) : joins (edit (header a b) v) v := by
  unfold joins
  decide +revert +kernel

theorem attached (a b : Bool) (s : Tape) (v : Bool) :
    joins (edit (body a b s) v) v := by
  have eq (n i : Nat) (hi : i<30) :
      passes (edit (body a b s) v) n i=passes (edit (header a b) v) n i := by
    induction n generalizing i with
    | zero =>
      rw [passes,passes,edit,edit,through (n:=30) (x:=body a b s) (y:=header a b)
        (fun i l => if_pos l) 4 i hi]
    | succ n ih => exact same_prefix ih i hi
  intro j
  rw [before (eq j.val)]
  exact finite a b v j

theorem along (x : Tape) (n i : Nat) :
    state x (n+i)=carry (state x n) (drop x n) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,state,ih,carry];rfl

theorem handover (x : Tape) (n : Nat) :
    drop (scan x) n=send (state x n) (drop x n) := by
  funext i
  rw [drop,scan,Nat.add_assoc,along]
  rfl

theorem initial (x : Tape) : send cold x=scan x := by
  have h := handover x 0
  have z (u : Tape) : drop u 0=u := by funext i;simp [drop]
  rw [z,z] at h
  exact h.symm

theorem clear (x : Tape) (v : Bool) (h : joins x v) (n : Nat) (lo : n≤4) :
    drop (passes x n) 30=passes (drop x 30) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := h ⟨n,by omega⟩
    simp only [if_neg (show n≠4 by omega)] at e
    rw [passes,passes,handover,e,initial,ih (by omega)]

theorem regains (a b : Bool) (s : Tape) (v : Bool) :
    drop (passes (edit (body a b s) v) 4) 30=s := by
  rw [clear _ v (attached a b s v) _ (by decide),fresh,reverse_cancel]

theorem launch (a b : Bool) (s : Tape) (v : Bool) :
    drop (passes (edit (body a b s) v) 5) 30=send (key v) s := by
  have e := attached a b s v ⟨4,by decide⟩
  change state (passes (edit (body a b s) v) 4) 30=key v at e
  rw [passes,handover,e,regains]

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Control
