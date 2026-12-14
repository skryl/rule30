import Rule30.TransitFrontRays

/-!
At any phase, sample consecutive carry rays from that phase onward,
once per full return of everything to their right. Their first n raw
bits enumerate every n-bit assignment exactly once in 2^n samples.
The recursion below finds observation times. It never edits a cell.
-/
namespace Rule30.Transit.Front
open Ruler Arithmetic

def sample (x : Row) (p : Nat) (r : Nat → Int) (i t m : Nat) : Tape :=
  fun k => frame x (t+p*2^i*m) (r (i+k))

def find (x : Row) (p : Nat) (r : Nat → Int) (i t : Nat) (w : Tape) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let m := find x p r i t w n
    if sample x p r i t m n = w n then m else m+2^n

variable {x : Row} {p : Nat} {r : Nat → Int} {i t m n : Nat} {w : Tape}

theorem Rays.periodic (h : Rays x p r) (i t m n d : Nat) :
    Agree n (sample x p r i t (m+2^n*d)) (sample x p r i t m) := by
  intro j lt
  rw [sample,sample,Nat.mul_add,← Nat.add_assoc,
    ← Nat.mul_assoc (p*2^i),Nat.mul_assoc p (2^i) (2^n),← Nat.pow_add]
  exact h.right (i+n) _ _ (h.earlier (by omega))

theorem Rays.invert (h : Rays x p r) (i t m n : Nat) :
    sample x p r i t (m+2^n) n = !sample x p r i t m n := by
  rw [sample,sample,Nat.mul_add,← Nat.add_assoc,Nat.mul_assoc p (2^i) (2^n),← Nat.pow_add,h.flip]

theorem Rays.finds (h : Rays x p r) (i t n : Nat) (w : Tape) :
    let m := find x p r i t w n
    m<2^n ∧ Agree n (sample x p r i t m) w := by
  induction n with
  | zero => exact ⟨by simp [find],fun _ hi => by omega⟩
  | succ n ih =>
    dsimp only at ih ⊢
    let m := find x p r i t w n
    rw [find,Nat.pow_succ]
    split
    next e =>
      refine ⟨by omega,fun j lt => ?_⟩
      by_cases a : j=n
      · subst j;exact e
      exact ih.2 j (by omega)
    next e =>
      refine ⟨by omega,fun j lt => ?_⟩
      by_cases a : j=n
      · subst j
        rw [h.invert]
        exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ e
      have v := h.periodic i t m n 1
      rw [Nat.mul_one] at v
      exact (v j (by omega)).trans (ih.2 j (by omega))

theorem Rays.unique (h : Rays x p r) (lt : m<2^n)
    (e : Agree n (sample x p r i t m) w) : find x p r i t w n = m := by
  induction n generalizing m with
  | zero => rw [find];omega
  | succ n ih =>
    rw [find]
    by_cases small : m<2^n
    · rw [ih small (fun j hj => e j (by omega)),if_pos (e n (by omega))]
    rw [Nat.pow_succ] at lt
    let a := m-2^n
    have low : a<2^n := by unfold a;omega
    have eq : a+2^n=m := by unfold a;omega
    have v := h.periodic i t a n 1
    rw [Nat.mul_one,eq] at v
    have left := ih low (fun j hj => (v j hj).symm.trans (e j (by omega)))
    have right := h.invert i t a n
    rw [eq,e n (by omega)] at right
    rw [left,right,if_neg (by simp),eq]

theorem Rays.appears (h : Rays x p r) (i t n d : Nat) (w : Tape) :
    Agree n (sample x p r i t (find x p r i t w n+2^n*d)) w := by
  intro j lt
  exact (h.periodic _ _ _ _ _ j lt).trans ((h.finds _ _ _ _).2 j lt)

end Rule30.Transit.Front
