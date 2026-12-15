import Rule30.ForwardLoomDuelChronology

/-! Exact launch ages cannot be constant across distinct words
once their original symbols have been consumed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path
open Pulse (Word)
open CTS (Program)

theorem distinctAges {p : Program} {u v : Word} {i : Nat}
    (a : live p u i) (b : live p v i) (e : u.length≤i) (f : v.length≤i)
    (h : elapsed p u i=elapsed p v i) : u=v := by
  have q := (reaches a).2
  have r := (reaches b).2
  rw [h,formula 0,formula (3*i)] at q
  rw [formula 0,formula (3*i)] at r
  have l : body u+2^(3*i)*(body (state p v i).tape+1)=
      body v+2^(3*i)*(body (state p u i).tape+1) := by
    simp only [Nat.pow_zero,Nat.one_mul] at q r
    omega
  have s := congrArg (· % 2^(3*i)) l
  dsimp only at s
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bounded u) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bounded v) (Nat.pow_le_pow_right (by decide) (by omega)))] at s
  apply Fast.tape
  rw [s]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bounded v)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path

namespace Rule30.SparseTag.Duel

theorem different (m n : Nat) (b : Bool) : (plan m n b).ticks≠(plan m n (!b)).ticks := by
  intro h
  rw [ForwardLoom.Duel.Layout.ticks,ForwardLoom.Duel.Layout.ticks,age,age] at h
  have e := Nat.eq_of_mul_eq_mul_left
    (Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.seed program).positive h
  have u := Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.distinctAges
    (valid m n b) (valid m n (!b)) (by rw [length];unfold index;omega)
      (by rw [length];unfold index;omega) e
  have f := congrArg flag u
  rw [flagValue,flagValue] at f
  exact (by decide : ∀ z : Bool,z≠(!z)) b f

end Rule30.SparseTag.Duel
