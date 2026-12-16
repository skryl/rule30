import Rule30.TrackSpanWalk

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Every row visited by the external walk, including the
unique stopping visit when one exists. -/

open Queue.Flare.Focus.Path (live)

variable (P w : Word)

theorem path (j : Nat) (y : Row) :
    Walk P (picture P w 0) j y ↔
      live (table P) (Weave.input w) j ∧ y=picture P w j := by
  induction j generalizing y with
  | zero => rw [Walk];exact ⟨fun h => ⟨fun _ l => (Nat.not_lt_zero _ l).elim,h⟩,And.right⟩
  | succ j ih =>
    rw [Walk]
    have c := closed P w j
    constructor
    · rintro ⟨z,d,a,h,rfl⟩
      obtain ⟨l,rfl⟩ := (ih z).mp a
      rw [picture] at h
      cases g : (atRank P w j).tape with
      | nil => rw [g,finish] at h;cases h
      | cons b v =>
        rw [g] at c
        rw [g,consume P j c] at h
        rw [←Option.some.inj h]
        refine ⟨?_,step P l g⟩
        intro i b
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|p
        · change (atRank P w i).tape≠[]
          rw [g];simp
        exact l i p
    rintro ⟨a,rfl⟩
    have l : live (table P) (Weave.input w) j := fun i b => a i (by omega)
    cases g : (atRank P w j).tape with
    | nil => exact (a j (by omega) g).elim
    | cons b v =>
      rw [g] at c
      refine ⟨_,_,(ih _).mpr ⟨l,rfl⟩,?_,(step P l g).symm⟩
      rw [picture,g,consume P j c]

theorem signal (j : Nat) :
    Action P (picture P w j) none ↔ CTS.halted (atRank P w j) := by
  rw [picture,action,bottom,answer]
  split
  · rename_i h
    exact iff_of_true rfl ((inspect P (closed P w j) j).mp h)
  rename_i h
  exact iff_of_false (by simp) (mt (inspect P (closed P w j) j).mpr h)

theorem correct :
    Report P (picture P w 0) ↔ Weave.Stops (Track.machine P).compile (false,w) := by
  rw [first,Report]
  constructor
  · rintro ⟨j,y,h,a⟩
    obtain ⟨l,rfl⟩ := (path P w j y).mp h
    exact ⟨j,l,(signal P w j).mp a⟩
  rintro ⟨j,l,h⟩
  exact ⟨j,_,(path P w j _).mpr ⟨l,rfl⟩,(signal P w j).mpr h⟩

end Rule30.TrackSignal.Span
