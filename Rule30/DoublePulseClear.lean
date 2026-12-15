import Rule30.DoublePulseCode

/-!
The long high interval never creates an extra marker. A marker cannot
immediately follow a high. With a low driving bit, the seven bits to its
right have just four possible layers of predecessors of the target.
-/
namespace Rule30.Double.Pulse

private def rank (u : Nat) : Nat :=
  if u=83 then 1
  else if u=14 ∨ u=54 ∨ u=86 then 2
  else if u=4 ∨ u=12 ∨ u=20 ∨ u=52 ∨ u=84 then 3
  else if u=56 ∨ u=120 then 4
  else if u=16 then 5 else 0

private def level (q : Nat) := rank ((q >>> 1)%128)

private theorem bound (q : Nat) : level q≤5 := by
  exact (show ∀ i : Fin 128, rank i.val ≤ 5 by decide +kernel)
    ⟨(q >>> 1)%128, Nat.mod_lt _ (by decide)⟩

private theorem tick (q : Nat) :
    (rank (H q%128)=1 → q.testBit 0=false) ∧
    (q.testBit 0=false → 0<rank (H q%128) → rank (H q%128)<level q) := by
  have check : ∀ x : Fin 512,
      (rank (H x.val%128)=1 → x.val.testBit 0=false) ∧
      (x.val.testBit 0=false → 0<rank (H x.val%128) → rank (H x.val%128)<level x.val) :=
    by decide +kernel
  have e := check ⟨q%512,Nat.mod_lt _ (by decide)⟩
  have a : H (q%512)%128=H q%128 :=
    H_low (m:=7) (n:=9) (by decide) (Nat.mod_mod _ _)
  have b : level (q%512)=level q := by
    unfold level
    rw [show 512=2^9 by decide]
    exact congrArg rank (shift_low (k:=1) (m:=7) (n:=9) (by decide) (Nat.mod_mod _ _))
  have c : (q%512).testBit 0=q.testBit 0 := by
    rw [show 512=2^9 by decide,Nat.testBit_mod_two_pow]
    simp
  simpa only [a,b,c] using e

private theorem at_marker {q : Nat} (e : q%512=167) : level q=1 := by
  rw [level,Nat.shiftRight_eq_div_pow,show q/2^1%128=83 by omega]
  rfl

variable {x d g : Nat} {b : Nat → Bool}

private theorem advance (lt : d<g) :
    level (path x g b d) = rank (H (path x g b (d+1))%128) := by
  rw [level,path_step lt,Nat.shiftRight_eq_div_pow]
  have h : (b d).toNat<2 := by cases b d <;> decide
  rw [show (2*H (path x g b (d+1))+(b d).toNat)/2^1=H (path x g b (d+1)) by omega]

theorem after_one (lt : d+1<g) (hi : b (d+1)=true) : path x g b d%512≠167 := by
  intro e
  have a := at_marker e
  rw [advance (by omega)] at a
  have bad := (tick _).1 a
  rw [path_bit lt,hi] at bad
  contradiction

theorem after_blanks (lt : d+5<g) (blank : ∀ i<5, b (d+i+1)=false) :
    path x g b d%512≠167 := by
  intro e
  have h (i : Nat) (l : i≤5) : i+1≤level (path x g b (d+i)) := by
    induction i with
    | zero => exact Nat.le_of_eq (at_marker e).symm
    | succ i ih =>
      have p := ih (by omega)
      rw [advance (by omega)] at p
      have t := (tick (path x g b (d+i+1))).2
        ((path_bit (by omega)).trans (blank i l)) (by omega)
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt p t)
  exact absurd (Nat.le_trans (h 5 (by decide)) (bound _)) (by decide)

end Rule30.Double.Pulse
