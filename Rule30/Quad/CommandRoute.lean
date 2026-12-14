import Rule30.Quad.CommandLimit

/-!
An ordinary sequence of keep and invert instructions is a lossless
route for an earlier result. Independently of the high words, changing
only the source reverses every carried result and changes whether the
first subsequent selective gate can read its data.
-/
namespace Rule30.Quad.Command.Route
open Fresh (assign)
open Compact (alarm)

def pass (op : Op) := op=Op.keep ∨ op=Op.invert
def clearTo (P : Program) (n : Nat) := ∀ i<n, pass (current P i).op

variable {x y : Row} {P : Program} {n : Nat}

theorem stage (h : Read x P.wire) (n : Nat) :
    Read (run x (n*272)) (current P n).wire := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [(current P n).begin] at ih
    rw [current,Nat.succ_mul,run_add]
    exact ih.pin.2.2.2

theorem carry (h : Read x P.wire) (s : Read y P.wire) (d : x 1≠y 1)
    (a : clearTo P n) : run x (n*272) 1≠run y (n*272) 1 := by
  induction n with
  | zero => exact d
  | succ n ih =>
    have z := ih (fun i hi => a i (by omega))
    have i := stage h n
    have j := stage s n
    rw [(current P n).begin] at i j
    rw [Nat.succ_mul,run_add,run_add,i.pin.2.1,j.pin.2.1]
    rcases a n (by omega) with e|e <;> rw [e] <;> simpa [apply] using z

def opposite (x : Row) := assign x 1 (!x 1)

theorem sends (h : Read x P.wire) (a : clearTo P n) :
    run x (n*272) 1≠run (opposite x) (n*272) 1 ∧
    (alarm.fires (run (opposite x) (n*272)) ↔ ¬ alarm.fires (run x (n*272))) := by
  have q : Read (opposite x) P.wire := h.replace _
  have k := carry h q (by simp [opposite,assign]) a
  refine ⟨k,?_⟩
  rw [Compact.fires,Compact.fires,and_iff_right (stage q n).marker,
    and_iff_right (stage h n).marker]
  cases e : run x (n*272) 1 <;> cases f : run (opposite x) (n*272) 1 <;> simp_all

theorem selects (h : Read x P.wire) (a : clearTo P n)
    (m : selective (current P n).op) :
    enabled (run (opposite x) (n*272)) ↔ ¬enabled (run x (n*272)) := by
  have q : Read (opposite x) P.wire := h.replace _
  have i := stage h n
  have j := stage q n
  have z := (sends h a).2
  rw [Compact.fires,Compact.fires,and_iff_right j.marker,and_iff_right i.marker] at z
  rw [(current P n).begin] at i j
  rw [j.choice m,i.choice m]
  exact z

theorem forever (h : Read x P.wire) (u : ∀ n, pass (current P n).op) (n : Nat) :
    alarm.fires (run (opposite x) (n*272)) ↔ ¬alarm.fires (run x (n*272)) :=
  (sends h (fun i _ => u i)).2

theorem cyclic (op : Op) (q : pass op) (p : Bool) (a i : Nat) :
    let x := seed ⟨op,[]⟩ p a
    let y := run x (i*272+8)
    ∀ n, alarm.fires (run (opposite y) (n*272)) ↔ ¬alarm.fires (run y (n*272)) := by
  let P : Program := ⟨op,[]⟩
  have k (n : Nat) : current P n=P := by
    induction n with
    | zero => rfl
    | succ n ih => rw [current,ih];rfl
  have h := live (prepared P p a) i
  rw [k] at h
  exact forever h (fun n => by rw [k];exact q)

end Rule30.Quad.Command.Route
