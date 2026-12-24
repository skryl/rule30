import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankGate

/-!
The least differing ray is computable and is preserved under any common input trace.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Split (x y : Tape) (j : Nat) : Prop where
  same : ∀i<j,x i=y i
  head : x j≠y j

def seek (x y : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => let q := seek x y n
           if x q=y q then n+1 else q

def tap (m : Nat) := seek (cycle (2^m)) seed (132+30*2^m)

variable {x y : Tape} {j k n : Nat}

theorem scanning (x y : Tape) (n : Nat) :
    seek x y n≤n ∧ (∀i<seek x y n,x i=y i) ∧
    (x (seek x y n)=y (seek x y n) → seek x y n=n) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun i l => False.elim (by simp [seek] at l),fun _ => rfl⟩
  | succ n ih =>
    rw [seek]
    split
    · rename_i g
      have e := ih.2.2 g
      refine ⟨Nat.le_refl _,?_,fun _ => rfl⟩
      intro i l
      by_cases a : i<seek x y n
      · exact ih.2.1 i a
      rw [show i=seek x y n by omega,g]
    rename_i g
    exact ⟨by omega,ih.2.1,fun h => False.elim (g h)⟩

theorem limit (m : Nat) : tap m≤132+30*2^m := (scanning _ _ _).1

theorem first (m : Nat) : Split (cycle (2^m)) seed (tap m) := by
  obtain ⟨q,l,g⟩ := changes (r:=2^m) (by exact Nat.pow_pos (by decide))
  unfold tap
  obtain ⟨_,v,e⟩ := scanning (cycle (2^m)) seed (132+30*2^m)
  refine ⟨v,?_⟩
  intro h
  have u := e h
  rw [u] at h v
  apply g
  rcases Nat.eq_or_lt_of_le l with a|a
  · rw [a];exact h
  exact v _ a

theorem Split.only (h : Split x y j) (v : Split x y k) : j=k := by
  rcases Nat.lt_trichotomy j k with l|l|l
  · exact False.elim (h.head (v.same _ l))
  · exact l
  exact False.elim (v.head (h.same _ l))

theorem Split.step (h : Split x y j) (q : Carry) :
    Split (fill q x) (fill q y) j := by
  refine ⟨fillLocal h.same q,?_⟩
  unfold Ne
  have g := h.head
  match j with
  | 0 => rw [fill,fill,Bool.xor_left_inj];exact g
  | 1 => rw [fill,fill,h.same 0 (by decide),Bool.xor_left_inj];exact g
  | i+2 =>
    rw [fill,fill,push,push,h.same i (by omega),h.same (i+1) (by omega),
      Bool.xor_left_inj]
    exact g

theorem Split.walk (h : Split x y j) (a : Trace) :
    Split (fillTrace a x) (fillTrace a y) j := by
  induction a with
  | nil => exact h
  | cons q a ih => exact ih.step q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
