import Rule30.CopperGuardFieldOrbit

/-!
The one scheduled contact is later than the actual read and
its repetitions, and later than the draining arm's true empty
tape. The comparison uses a capacity bound at R, independent
of all supplied data and the actual number of late choices.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open GuardThread (Rail)
open Queue.Binary (capacity)

variable (x y : Word)

theorem ratio : 4*endAt x y≤5*command x y := by
  have h := (limits x y).2.1
  unfold endAt command R J F
  omega

theorem capacityBound (i : Nat) (h : Access x y i) :
    (tape x y i).length≤5*N x.length y.length+4+20*i := by
  obtain ⟨_,_,a⟩ := Queue.Binary.reaches (c:=board x y) rfl h
  change (tape x y i).length≤capacity (board x y) (Queue.Fast.raw source).length i at a
  have l : age 0 (code x y)<2^(5*N x.length y.length+4) := by
    have g := GuardBobbin.upper 0 (code x y)
    rw [length,Nat.zero_add,Nat.add_assoc] at g
    exact g
  have p : age 0 (code x y)≠0 := by rw [age,Nat.pow_zero,Nat.one_mul];omega
  have g := (Nat.log2_lt p).mpr l
  rw [capacity,show (board x y).E=age 0 (code x y) from rfl,
    show (Queue.Fast.raw source).length=21 by decide] at a
  omega

theorem earlierAge (i : Nat) (l : i≤endAt x y) :
    age i (tape x y i)<GuardScreen.target (setup x.length y.length) (ref x.length y.length) := by
  have f := ratio x y
  have b := capacityBound x y i (early x y i l)
  apply Nat.lt_of_lt_of_le (GuardBobbin.upper _ _)
  apply Nat.le_trans _ (floor _ _)
  exact Nat.pow_le_pow_right (by decide) (by unfold command at f;unfold bound;omega)

theorem before (i : Nat) (l : i≤endAt x y) :
    date x y i<T x.length y.length := by
  have g := absolute x y i (early x y i l)
  have e := earlierAge x y i l
  rw [pin] at g
  rw [T,Rail.date]
  change (rig x.length y.length).stride*launch x y i<_
  apply Nat.mul_lt_mul_of_pos_left _ (rig x.length y.length).positive
  change launch x y i<GuardScreen.target (setup x.length y.length) (ref x.length y.length)-
    E x.length y.length+(plan x.length y.length).t
  omega

theorem within (i : Nat) (l : Access x y i) (u : true∉x) :
    date x y i<(rig x.length y.length).due := by
  have f := before x y i (((access _ _ _).mp l).resolve_left u)
  rw [Rail.afterContact]
  unfold T at f;omega

theorem spent (h : true∉x) :
    let j := endAt x y
    Reads x y j j [] ∧ date x y j<T x.length y.length ∧
      Watched.Control.First (row x y) (rig x.length y.length).due :=
  ⟨(parsed _ _ _ (early x y _ (Nat.le_refl _)) _ _).mpr
    ⟨rfl,((timing x y _).mpr ⟨h,Nat.le_refl _⟩).symm⟩,
    before x y _ (Nat.le_refl _),report x y h⟩

end Rule30.Copper.GuardField
