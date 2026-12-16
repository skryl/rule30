import Rule30.PentaVeilRead

/-! The reader follows a physical cyclic tag update with a genuine mask
visit between a producing head and the next launch. -/
namespace Rule30.Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
set_option Elab.async false

theorem earlier (m k e t L : Nat) (l : m≤e) (r : k<e)
    (b : t<8^e) (h : 0<L) :
    t+8^k<due m e L := by
  have a : 8^m≤8^e := Nat.pow_le_pow_right (by decide) l
  have f : 8^k≤8^e := Nat.pow_le_pow_right (by decide) (by omega)
  have g : 8^e≤8^(e+L-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have c := lengths m
  rw [due,period,base];omega

theorem later (m e : Nat) (M : Key) (v : List Bool) (l : m≤e) (h : 0<v.length) :
    due m e v.length<8^e*paint 0 M v := by
  have a := Nat.mul_le_mul_left (8^e) (weight M v h)
  have f := due_eq m e _ l h
  rw [period,show e+v.length-1=e+(v.length-1) by omega,Nat.pow_add,Nat.mul_left_comm 4] at f
  have g : 0<base m := by unfold base;omega
  omega

theorem times (p : CTS.Program) (q : Panel) (x : Row) (t : Nat)
    (l : origin t≤width t) (r : cursor t<width t) (b : t<8^(width t)) :
    t<readAt t ∧ readAt t≤advance p q x t ∧
    (0<(write p q x t).length →
      readAt t<due (origin t) (width t) (write p q x t).length ∧
      due (origin t) (width t) (write p q x t).length<advance p q x t) := by
  have h : 0<8^(cursor t) := Nat.pow_pos (by decide)
  have a : 8^(cursor t)≤8^(cursor t)*fee (front t) := by rw [fee];split <;> omega
  rw [advance,readAt]
  refine ⟨by omega,by omega,fun u => ⟨earlier _ _ _ _ _ l r b u,?_⟩⟩
  have g := later _ _ (keyAt q x (origin t) (width t) (write p q x t).length)
    (write p q x t) l u
  exact Nat.lt_of_lt_of_le g (Nat.le_add_left ..)

theorem advance_eq (p : CTS.Program) (q : Panel) (m s k : Nat) (d : Bool)
    (w : List Bool) (l : m≤k+(d::w).length) (h : k<m → mask q m s k=d) :
    advance p q (q.stream s) (face m k (mask q m s) (d::w)) =
      face m (k+1) (mask q m s) (w++issue p k d) := by
  obtain ⟨a,b,c⟩ := parse m k (mask q m s) (d::w) l
  rw [advance]
  simp only [write,a,b,c,physical q m s k d w l h,
    front_digit m k _ d w l,encoded q m s _ _ l,pop_cost]
  rw [show k+(d::w).length=k+1+w.length by simp;omega,append_cost _ _ _ _ _
    (by rw [List.length_cons] at l;omega)]

end Rule30.Penta.Veil
