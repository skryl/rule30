import Rule30.CopperRefrainMirror

/-! The calibrated phase-five head retains its old address and instant. Even with the corrections the first complete stationary report fits inside the same later phase-four high. -/
namespace Rule30.Copper.Refrain
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)
open Forte (rig)

private theorem inside (q : Socket) (u : Word) (L t : Nat)
    (a : q.elapsed=Forte.moment q.command L t) (e : Forte.Inside q u L) :
    date q u (q.command+7)<q.tick := by
  have b := Forte.early q.command L _ e.composing.now
  have r := bound (Chant.reader q u) (q.command+7)
  have z : 2^(q.command+7)≤Forte.unit q.command L :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have f := (Forte.bounds q.command L t).1
  rw [date,Socket.tick,a]
  apply Nat.mul_lt_mul_of_pos_left _ (Unison.bright q)
  unfold instant Queue.Binary.elapsed
  omega

theorem overlap (x y : Nat) :
    let q := rig x y
    let i := q.command+7
    sensor x y i=true ∧ launch x y i<q.tick ∧ q.tick<Bellows.date x y ∧
      Bellows.date x y+1<launch x y (i+1) := by
  have g := (Forte.joint x y).2
  refine ⟨Option.some.inj ((launchHead x y _).symm.trans g.composing.high),?_,
    (Forte.simultaneous x y).2.2.1,Nat.lt_of_lt_of_le g.before (base _ _ _)⟩
  apply inside _ _ _ (Scale.date (min x y) (max x y)) _ g
  rw [Forte.setup]
  rfl

private theorem startLength (x y : Nat) : (tape x y).length+3≤(rig x y).command := by
  rw [Forte.setup]
  by_cases h : x≤y
  · rw [Nat.min_eq_left h,Nat.max_eq_right h]
    exact Forte.late (a:=x) (b:=y) (v:=true) (by
      rcases Nat.eq_or_lt_of_le h with e|e
      · exact Or.inr ⟨e,rfl⟩
      exact Or.inl e)
  have g := Nat.lt_of_not_ge h
  rw [Nat.min_eq_right (Nat.le_of_lt g),Nat.max_eq_left (Nat.le_of_lt g)]
  exact Forte.late (a:=y) (b:=x) (v:=false) (Or.inl g)

theorem startAge (x y : Nat) : age 0 (tape x y)≤2^(rig x y).command := by
  rw [age,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_lt (Verse.bound _ (Nat.le_refl _)))
    (Nat.pow_le_pow_right (by decide) (startLength x y))

end Rule30.Copper.Refrain
