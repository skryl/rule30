import Rule30.BobbinLogicDialSize

/-! A uniform bound for all menu rows, including the timing programs
that select the successor letters. These costs count original input
residues, independently of elapsed source commands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
open Action (rep)
open Drift (flat)
set_option Elab.async false

theorem wrapped (s t a b : Tape) (f : Form) (d : Nat)
    (l : s.length = d) (k : t.length = d) :
    ink (enclose s t a b f) ≤
      120*((d+1)/2)^3 + Drift.price d * (a.length + b.length) + ink f := by
  have i := Drift.size (flat s.length) s a (by rw [flat,List.length_replicate])
  have j := Drift.size t (flat t.length) b (by rw [flat,List.length_replicate])
  have e : (flat s.length).length = d := by rw [flat,List.length_replicate,l]
  rw [e] at i
  rw [←k] at l e i ⊢
  rw [enclose,ink,ink,ink,ink,front,Nat.mul_add]
  omega

theorem steering_size (k : Nat) : (rep steering k).length = 37*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep,List.length_append,ih,show steering.length=37 by rfl]
    omega

theorem pin_bound (a r : Digit) : ink (pin a r) ≤ 160675 := by
  have h := wrapped route route (rep steering r.val) (rep steering (5-r.val))
    (test a) 22 rfl rfl
  rw [steering_size,steering_size,show Drift.price 22 = 5 by rfl,
      show ∀ p : Digit, ink (test p) = 30 by decide] at h
  rw [pin]
  omega

theorem column_bound (v : Column) : ink (column v) ≤ 1294895 := by
  have h := wrapped (scanPath false) (scanPath true) [] [] (row v) 31 rfl rfl
  rw [List.length_nil,Nat.zero_add,Nat.mul_zero,row,ink,ink,ink,ink] at h
  have a := pin_bound 0 (v 0)
  have b := pin_bound 1 (v 1)
  have c := pin_bound 2 (v 2)
  have d := pin_bound 3 (v 3)
  have e := pin_bound 4 (v 4)
  rw [column,row]
  omega

theorem constant_bound (w : Tape) : ink (constant w) ≤ 122880 + 30*w.length := by
  rw [constant,ink]
  exact Drift.deposit_size 31 w

theorem unit_bound (u : Rows) : ink (unit u) ≤ 2712760 := by
  have a := constant_bound [1,1,1]
  have b := column_bound (fun p => high (u p))
  have c := column_bound (fun p => low (u p))
  rw [unit,ink,ink]
  rw [show ([1,1,1] : Tape).length = 3 by rfl] at a
  omega

theorem stream_bound (u : Rows) (k : Nat) : ink (stream k u) ≤ 2712760*k := by
  induction k generalizing u with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [stream,ink]
    have a := unit_bound u
    have b := ih (fun p => (u p).tail)
    omega

theorem table_bound (c : Menu) : ink (table c) ≤ 123000 + 2712760*width (command c) := by
  rw [table,ink]
  exact Nat.add_le_add (constant_bound _) (stream_bound ..)

theorem budget (r m n : Nat) (c : Menu) :
    (tape r c m n).length ≤
      (50*width (command c)) * (120*(3*r+25)^3 + m+n+301) +
      (35*width (command c)+2) * (30*(3*r+25)^3) +
      30*(123000 + 2712760*width (command c)) := by
  have h := price r m n (table c)
  rw [(table_size c).1,(table_size c).2] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left 30 (table_bound c)) _)

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
