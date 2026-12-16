import Rule30.DoubleRelayBobbinTrackRetrySparseSingle

/-! For n steps past an initial prefix u, the lower octal digits
are the digitwise complement of u padded with sevens. The rest of
the same integer is the complete body at the current frontier. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable {u v : Word} {t n : Nat}

def Layout (t n : Nat) (u v : Word) :=
  u.length≤n ∧ t+(Queue.body u+1)=2^(3*n)*(Queue.body v+1)

theorem identifies (h : Layout t n u v) :
    address t=n ∧ (passed t=true ↔ u.length<n) := by
  induction n generalizing t u with
  | zero =>
    obtain ⟨l,e⟩ := h
    rw [show u=[] by exact List.eq_nil_of_length_eq_zero (by omega)] at *
    have d : t=Queue.body v := by simpa [Queue.body] using e
    have := Queue.twice v
    rw [address,passed,if_neg (by omega),if_neg (by omega)]
    simp
  | succ n ih =>
    obtain ⟨l,e⟩ := h
    rw [Nat.mul_succ 3 n,Nat.pow_add,Nat.mul_comm _ (2^3),Nat.mul_assoc] at e
    cases u with
    | nil =>
      rw [Queue.body] at e
      have z := ih (t:=t/8) (u:=[]) ⟨Nat.zero_le _,by rw [Queue.body];omega⟩
      rw [address,passed,if_pos (by omega),if_pos (by omega),z.1,
        decide_eq_true (show t%8=7 by omega)]
      simp
    | cons b u =>
      rw [Queue.body] at e
      rw [List.length_cons] at l ⊢
      have z := ih (t:=t/8) (u:=u) ⟨by omega,by
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at e <;> omega⟩
      have d : t%2=1 ∧ t%8≠7 := by
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at e <;> omega
      rw [address,passed,if_pos d.1,if_pos d.1,z.1,decide_eq_false d.2,Bool.false_or,z.2]
      omega

theorem parts (h : Layout t n u v) :
    t/2^(3*n)=Queue.body v ∧ t%2^(3*n)+Queue.body u+1=2^(3*n) := by
  obtain ⟨l,e⟩ := h
  have r := Nat.lt_of_lt_of_le (Queue.bounded u)
    (Nat.pow_le_pow_right (by decide) (show 3*u.length≤3*n by omega))
  rw [Nat.mul_add,Nat.mul_one] at e
  let a := 2^(3*n)-(Queue.body u+1)
  have y : t=a+2^(3*n)*Queue.body v := by unfold a;omega
  have b : a<2^(3*n) := by unfold a;omega
  rw [y,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt b,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
  unfold a
  omega

variable (p : CTS.Program) (w : Word) (n : Nat)
local notation "Q" => Queue.panel p

theorem divisible : (Q).P∣elapsed p w n := by
  induction n with
  | zero => exact Nat.dvd_zero _
  | succ n ih => rw [elapsed];exact Nat.dvd_add ih (Nat.dvd_mul_right ..)

theorem layout_late (h : w.length≤n) :
    Layout (cursor p (actual p w n)) n w (tape p w n) := by
  have z := launch p w n
  rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.add_comm] at z
  exact ⟨h,z⟩

theorem late_address (h : w.length≤n) :
    address (cursor p (actual p w n))=n :=
  (identifies (layout_late p w n h)).1

theorem late_eq (h : w.length≤n) :
    late p n (cursor p (actual p w n))=actual p w n := by
  rw [late,(parts (layout_late p w n h)).1,Reader.triples]
  simp only [cursor,actual,Nat.mul_div_cancel' (divisible p w n),Queue.limit]

theorem late_mode (h : w.length<n) : passed (cursor p (actual p w n))=true :=
  (identifies (layout_late p w n (Nat.le_of_lt h))).2.mpr h

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
