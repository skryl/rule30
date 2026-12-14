import Rule30.RotatingWrite

/-!
The recurring instructions have a local clock. Reading just 19 cells
detects the start of a cycle, including in the interior of a burst.
-/
namespace Rule30.Rotor
open Ruler

private def absent (w : Nat) : Nat → Bool
  | 0 => true
  | d+1 => decide (rotate w % 2^19 ≠ drive) && absent (rotate w) d

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem check : absent drive 3704=true := by decide +kernel

private theorem missed {w n : Nat} (h : absent w n=true) (t : Nat) (lo : 0<t) (hi : t≤n) :
    rounds w t % 2^19 ≠ drive := by
  induction n generalizing w t with
  | zero => omega
  | succ n ih =>
    rw [absent,Bool.and_eq_true,decide_eq_true_eq] at h
    cases t with
    | zero => omega
    | succ t =>
      rw [rounds]
      by_cases z : t=0
      · rw [z,rounds];exact h.1
      exact ih h.2 _ (by omega) (by omega)

theorem exact_period (t : Nat) : (∀ k : Nat, k<19 → frame ground t k=ground k) ↔
    t%3705=0 := by
  have cycle (n : Nat) : frame ground (3705*n)=ground := by
    induction n with
    | zero => simp [origin]
    | succ n ih => rw [Nat.mul_succ,add,ih,returns]
  have cut : frame ground t = frame ground (t%3705) := by
    calc
      _ = frame ground (3705*(t/3705)+t%3705) := congrArg (frame ground) (Nat.div_add_mod t 3705).symm
      _ = _ := by rw [add,cycle]
  rw [cut]
  constructor
  · intro h
    apply Classical.byContradiction;intro nz
    apply missed check (t%3705) (by omega) (by omega)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases sm : i<19
    · have p := h i sm
      rw [ground,iterate_ring,pattern,pattern,show ((i:Int)%19).toNat=i by omega] at p
      simp [sm,p]
    have z := Nat.testBit_mod_two_pow drive 19 i
    rw [show drive%2^19=drive by rfl] at z
    simp [sm] at z
    simp [sm,z]
  intro h k _
  rw [h,origin]

/-- A local test on nineteen consecutive physical sites. -/
def signal (x : Row) (j : Int) := ∀ k : Nat, k<19 → x (j+1+k)=ground k

theorem Powered.signal {x : Row} {j : Int} {n t : Nat} (h : Powered x j n)
    (room : t+10≤n) :
    Rotor.signal (frame x t) j ↔ t%3705=0 := by
  have eq (k : Nat) (hk : k<19) : frame x t (j+1+k)=frame ground t k := by
    have u : frame x t (j+1+k)=frame (fun r => ground (r+(-(j+1)))) t (j+1+k) := by
      apply light_cone
      intro i lo hi
      rw [h _ (by omega) (by omega)]
      rfl
    rw [u,shift_frame,show j+1+↑k+-(j+1)=↑k by omega]
  rw [← exact_period]
  exact ⟨fun z k hk => (eq k hk).symm.trans (z k hk),
    fun z k hk => (eq k hk).trans (z k hk)⟩

theorem Linked.clock {x : Row} {j : Int} {n t : Nat} (h : Linked x j n)
    (lt : t+10≤3705*n) :
    (signal (frame x t) (j+3) ↔ t%3705=0) ∧
    (signal (frame x (4485+t)) j ↔ t%3705=0) := by
  rw [add]
  exact ⟨h.power.signal (by omega),(show Powered (frame x 4485) j (3705*n) from h.lower.1).signal lt⟩

theorem dual_clock (z : Bank) (t : Nat) :
    (signal (frame (dual z) t) 3 ↔ t%3705=0) ∧
    (signal (frame (dual z) (4485+t)) 0 ↔ t%3705=0) :=
  (perpetual z (t+1)).clock (by omega)

end Rule30.Rotor
