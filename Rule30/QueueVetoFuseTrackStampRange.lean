import Rule30.QueueVetoFuseTrackStampWidth

/-! A later voltage on a longer word cannot land inside
the short word's first twelve generated commands. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Stamp
open Track (machine)
open Queue.Flare.Focus.Path (live)

variable {P w : Word} {i j : Nat}

theorem upper (h : Genuine P w j) :
    stamp P w j<2^(j+1+((atRank P w j).tape.length+2)) := by
  have v := (Queue.Binary.bounds (atRank P w j).tape).2
  rw [Nat.pow_add 2 (j+1)]
  apply Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq
    (show stamp P w j<2*value w+5+stamp P w j by omega) (aligned h))
  apply Nat.mul_le_mul_left
  rw [Nat.pow_succ 2 ((atRank P w j).tape.length+1)]
  have := Nat.two_pow_pos ((atRank P w j).tape.length+1)
  omega

theorem lower (h : Genuine P w j) (l : 0<w.length) (p : edge w≤j) :
    2^(20*w.length)≤stamp P w j := by
  have f : Genuine P w (edge w) := fun i g => h i (by omega)
  have r : stamp P w (edge w)≤stamp P w j := by
    rcases Nat.lt_or_eq_of_le p with u|rfl
    · exact Nat.le_of_lt (strict h u)
    exact Nat.le_refl _
  have z := (Queue.Binary.bounds (atRank P w (edge w)).tape).1
  rw [length] at z
  have g : 2^(20*w.length+1)≤2*value w+5+stamp P w (edge w) := by
    rw [aligned f,show 20*w.length+1=edge w+1+12*w.length by unfold edge;omega,
      Nat.pow_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have m := (Queue.Binary.bounds (Weave.input w)).2
  rw [←value,Weave.length] at m
  have b : 2^(8*w.length+3)≤2^(20*w.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 8*w.length+3=8*w.length+1+2 by omega,Nat.pow_add 2 (8*w.length+1)] at b
  rw [Nat.pow_succ] at g
  omega

theorem short (h : Genuine P w j) (l : j<edge w+12) :
    stamp P w j<2^(20*w.length+11) := by
  cases w with
  | nil =>
    have z : j=0 := by
      by_cases e : j=0
      · exact e
      exact (h 0 (by omega) rfl).elim
    subst j
    exact Nat.lt_trans (upper h) (show (2:Nat)^3<2^11 by decide)
  | cons b w =>
    have u := upper (allowed P b w)
    rw [twelve,show edge (b::w)+12+1+(12*w.length+8+2)=20*(b::w).length+11 by
      unfold edge;rw [List.length_cons];omega] at u
    exact Nat.lt_trans (strict (allowed P b w) l) u

theorem generated (h : Genuine P w j) (l : edge w≤j) (p : 0<w.length) :
    2^(edge w+2) ∣ 2*value w+5+stamp P w j := by
  rw [aligned h]
  rcases Nat.lt_or_eq_of_le l with a|rfl
  · exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  cases w with
  | nil => contradiction
  | cons b w =>
    obtain ⟨u,z⟩ := low P b w
    rw [z,body,Bool.toNat_false,Nat.pow_succ 2 (edge (b::w)+1)]
    exact Nat.mul_dvd_mul_left _ (by omega)

end Stamp
end Rule30.QueueVeto.FuseTrack
