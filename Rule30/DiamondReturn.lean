import Rule30.DiamondLink

/-!
All operations through a chosen finite address recur on the original
storage rays. A change at a write is also retained in this exact
sense all the way back to the input of later visits.
-/
namespace Rule30.Diamond
open Diagonal.Packets
open Ground (right)

def span (k : Nat) := 2^(512+436*k)

variable {r : Row} {j : Int} {p : Program} {c : Bool} {n k : Nat}

theorem repeat_at (p : Program) (c : Bool) (k t m : Nat) (i : Int)
    (ge : ray k-436≤i) :
    right (seed p c) (t+span k*m) i=right (seed p c) t i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← ih]
    have e := Cascade.prefix_period (seed p c) 75 (fun j h => blank p c j (by omega))
      (512+436*k) (t+span k*m) (75-i) (by unfold ray at ge;omega)
    unfold Cascade.frame at e
    rw [show 75+↑(t+span k*m+2^(512+436*k):Nat)-(75-i)=i+↑(t+span k*m+span k:Nat)
        by unfold span;omega,
        show 75+↑(t+span k*m:Nat)-(75-i)=i+↑(t+span k*m:Nat) by omega] at e
    exact e

theorem synced (p : Program) (c : Bool) (k t : Nat) (le : clock k≤t)
    (aligned : span k ∣ t-clock k) (d : Nat) (i : Int) (ge : ray k-436≤i) :
    right (seed p c) (t+d) i=right (seed p c) (clock k+d) i := by
  obtain ⟨m,h⟩ := aligned
  rw [show t+d=clock k+d+span k*m by omega]
  exact repeat_at p c k _ _ i ge

theorem scheduled (p : Program) (c : Bool) (k t : Nat) (le : clock k≤t)
    (aligned : span k ∣ t-clock k) :
    Step (seed p c) t (ray k) (eval p c k) (p k) := by
  have h := program p c k
  have e := synced p c k t le aligned
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (e 0 _ (by omega)).trans h.control
  · exact (e 0 _ (by omega)).trans h.low
  · exact (e 0 _ (by omega)).trans h.high
  · exact (e _ _ (by omega)).trans h.oldLow
  · exact (e _ _ (by omega)).trans h.oldHigh
  · exact (e _ _ (by omega)).trans h.steer
  · exact (e _ _ (by omega)).trans h.guard
  · exact (e _ _ (by omega)).trans h.toggled
  · exact (e _ _ (by omega)).trans h.command
  · exact (e _ _ (by omega)).trans h.target
  · exact (e _ _ (by omega)).trans h.returnBit
  exact (e _ _ (by omega)).trans h.result

theorem revisit (p : Program) (c : Bool) (k m : Nat) :
    Step (seed p c) (clock k+span k*m) (ray k) (eval p c k) (p k) := by
  apply scheduled _ _ _ _ (by omega)
  rw [Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_right _ _

def revised (p : Program) (c : Bool) (k : Nat) (u v : Bool) : Program :=
  alter p k (Cert.command (eval p c k) u v)

theorem revised_eval (p : Program) (c : Bool) (k : Nat) (u v : Bool) :
    eval (revised p c k u v) c k=eval p c k :=
  eval_eq c (by intro i lt;simp [revised,alter,show i≠k by omega])

theorem future (p : Program) (c : Bool) (k : Nat) (u v : Bool) (t : Nat) :
    run (assign (entry p c k) (index k) u v) t=
      run (seed (revised p c k u v) c) (clock k+48+t) := by
  rw [run_add _ (clock k+48),revised,Cert.command,at_write]
  rw [show updated (eval p c k) (v ^^ !(eval p c k))=v by
    cases eval p c k <;> cases v <;> rfl]

/-- A change of the two stored bits after the first operation is
still visible at every return. Their new values determine the old
bits, the later Toffoli, the decoder and all subsequent decisions. -/
theorem later_writes (p : Program) (c : Bool) (k : Nat) (u v : Bool) (m : Nat) :
    let x := eval p c k
    let q := revised p c k u v
    let t := clock k+span k*m
    right (seed q c) t (ray k-89)=u ∧
    right (seed q c) t (ray k-1)=(v ^^ (!x)) ∧
    right (seed q c) (t+48) (ray k-89)=u ∧
    right (seed q c) (t+48) (ray k-1)=v ∧
    right (seed q c) (t+109) (ray k-89)=rewrite x u v ∧
    right (seed q c) (t+288) (ray k-363)=route x u (!(rewrite x u v)) := by
  dsimp only
  have h := revisit (revised p c k u v) c k m
  have same : revised p c k u v k=(u,v ^^ !(eval p c k)) := if_pos rfl
  rw [revised_eval,same] at h
  have eq : updated (eval p c k) (v ^^ !(eval p c k))=v := by
    cases eval p c k <;> cases v <;> rfl
  refine ⟨h.low,h.high,h.toggled,h.command.trans eq,?_,?_⟩
  · exact h.target.trans (by rw [eq])
  exact h.result.trans (by rw [← table,eq])

end Rule30.Diamond
