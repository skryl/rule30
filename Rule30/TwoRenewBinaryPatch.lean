import Rule30.TwoRenewBinaryEdit

/-!
Changing the input and changing the written output can produce the
same new packet for all higher digits. This applies to every high bit
of an odd debit or an even credit, including a padded leading zero.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control

def place (x : Row) (i : Nat) := frame (frame x 3) (7*i)
def modified (x : Row) (i : Nat) := resume (place x i)
def leave (x : Row) (i k : Nat) := frame (modified x i) (7*(k+1))
def newWord (x : Row) (i k : Nat) :=
  (run x 4 3).toNat+
    2*(closed (frame x 3) i+2^i*((flip (place x i) 1).toNat+
      2*closed (modified x i) (k+1)))
def patched (u : Word) (d : Bool) (v : Word) := u++(!d)::v

variable {x y : Row} {d c z : Bool} {w u v : Word} {m : Mode}

theorem movable (h : Scan x y (d::w) m) :
    Scan (toggle x (-1)) y ((!d)::w) m := by
  change Held _ (Dense.load ((gate false (!d)).tape++(serial w).tape) _) _
  rw [Device.tape_append]
  exact (wire h.first).2

theorem neutral_step (d z : Bool) :
    advance d (neutral z)=neutral (z && !d) := by decide +revert +kernel

theorem no_carry (c : Bool) : initial c c=neutral c := by decide +revert +kernel

theorem still (u : Word) (z : Bool) :
    last u (neutral z)=neutral (z && decide (number u=0)) := by
  induction u generalizing z with
  | nil => simp [last,number]
  | cons d u ih =>
    rw [last,neutral_step,ih,number]
    cases d <;> cases z <;> simp [neutral,Nat.mul_eq_zero]

theorem Scan.same (h : Scan x y w (neutral z)) :
    closed x w.length=number w := by
  have b := h.balance.2
  rw [still] at b
  have c : ∀ z, credit (neutral z)=false ∧ debt (neutral z)=false := by decide
  simp only [(c _).1,(c _).2,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at b
  exact b

theorem Scan.prefix (h : Scan x y (u++v) m) : ∃ r, Scan x r u m := by
  have t : (serial (u++v)).tape=(serial u).tape++(serial v).tape := by
    clear h
    induction u with
    | nil => rfl
    | cons d u ih =>
      rw [List.cons_append,serial,serial,Device.seq,Device.seq]
      simp [ih]
  refine ⟨Dense.load (serial v).tape y,?_⟩
  rw [Scan,Device.Live,←Device.tape_append,←t]
  exact h

theorem Active.focus (h : Active x y c (u++d::v) c) :
    Scan (place x u.length) y (d::(v++[false])) (neutral (c && decide (number u=0))) := by
  have g := h.scan
  rw [List.append_assoc,List.cons_append,no_carry] at g
  have a := g.suffix
  rw [still] at a
  exact a

theorem Active.revise (h : Active x y c (u++d::v) c) :
    Scan (modified x u.length) y (v++[false])
      (advance (!d) (neutral (c && decide (number u=0)))) :=
  flip_gate h.focus.first

theorem Active.handoff (h : Active x y c (u++d::v) c) :
    Held (leave x u.length v.length) y (label (outcome c (patched u d v) c)) := by
  have r := h.revise.resume
  rw [List.length_append,List.length_singleton] at r
  rw [outcome,←high_finish,patched,List.append_assoc,List.cons_append,last_append,
    no_carry,still,last]
  exact r

end Rule30.Two.Renewal.Binary
