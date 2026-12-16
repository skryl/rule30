import Rule30.DoubleRelayBobbinTrackRetrySparseSingleLate

/-! Before the initial tape ends, the nominal count without appends
records precisely the complemented prefix. All provisional appends
are a Queue body, so their width is already implicit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable {p : CTS.Program} {w : Word} {n : Nat} {f : Credit}
local notation "Q" => Queue.panel p

theorem base_eq (h : Live p w n f) :
    f.base/(Q).P+(Queue.body (w.take n)+1)=2^(3*n) := by
  have l := h.1
  have e := h.2.2
  have a := Queue.append (w.take n) (w.drop n)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left l] at a
  rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,a,Nat.mul_add,Nat.mul_one] at e
  omega

theorem base_divides (h : Live p w n f) : (Q).P∣f.base := by
  have z := congrArg Reader.Cursor.nominal h.2.1
  change f.base+(Q).P*_ =elapsed p w n at z
  have d := divisible p w n
  rw [←z] at d
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr d

theorem upper (h : Live p w n f) :
    f.extension=Queue.body ((tape p w n).drop (w.length-n)) ∧
    f.extra=3*((tape p w n).drop (w.length-n)).length := by
  have l := h.1
  have d := h.2.2
  have z := congrArg Reader.Cursor.nominal h.2.1
  have a := congrArg Reader.Cursor.edge h.2.1
  change 3*w.length+f.extra=3*n+3*(tape p w n).length at a
  change f.base+(Q).P*_ =elapsed p w n at z
  have b := launch p w n
  rw [←z,Nat.add_mul_div_left _ _ (show 0<(Q).P from (Q).e.positive (Q).i),
    ←Nat.add_assoc,d,Queue.formula,Queue.formula,
    show 3*w.length=3*n+3*(w.length-n) by omega,Nat.pow_add 2 (3*n),Nat.mul_assoc,
    ←Nat.mul_add] at b
  have e := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) b
  have y : Queue.body (tape p w n)=Queue.body (w.drop n)+2^(3*(w.length-n))*f.extension :=
    by omega
  have b1 := Queue.bounded (w.drop n)
  rw [List.length_drop] at b1
  have v := Queue.append ((tape p w n).take (w.length-n)) ((tape p w n).drop (w.length-n))
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at v
  have t := Queue.bounded ((tape p w n).take (w.length-n))
  rw [List.length_take,Nat.min_eq_left (by omega)] at t
  have r := congrArg (fun x => x/2^(3*(w.length-n))) (y.symm.trans v)
  dsimp only at r
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt b1,Nat.div_eq_of_lt t] at r
  exact ⟨Nat.add_left_cancel r,by rw [List.length_drop];omega⟩

theorem layout_early (h : Live p w n f) :
    Layout (credit p n f) n (w.take n) ((tape p w n).drop (w.length-n)) := by
  refine ⟨by rw [List.length_take];omega,?_⟩
  rw [credit,←(upper h).1,Nat.mul_add,Nat.mul_one]
  have := base_eq h
  omega

theorem early_address (h : Live p w n f) : address (credit p n f)=n :=
  (identifies (layout_early h)).1

theorem early_mode (h : Live p w n f) : passed (credit p n f)=false := by
  apply Bool.eq_false_iff.mpr
  intro v
  have t := (identifies (layout_early h)).2.mp v
  rw [List.length_take,Nat.min_eq_left h.1] at t
  omega

theorem early_eq (h : Live p w n f) : early p n (credit p n f)=f := by
  have a := base_eq h
  have b : f.base/(Q).P<2^(3*n) := by omega
  have c := upper h
  rw [early,credit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b,
    Nat.mul_div_cancel' (base_divides h),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt b,Nat.zero_add,c.1,Reader.triples,←c.2,←c.1]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
