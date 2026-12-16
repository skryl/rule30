import Rule30.TrackChimePulse137Place

namespace Rule30.TrackChime.Pulse137
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)

/-! A fixed one-column predicate, with no supplied sampling
dates. The first possible completion moves arbitrarily far out. -/

open Steer.Motor.Signal (matchAt heard plateQuiet arrives)
def skips : Word → Nat
  | [] => 0
  | true::_ => 0
  | false::w => skips w+1

def pin (v : Word) := 238+548*skips v
def deadline (v : Word) := 52+65*((pin v-4)/19)

variable {x : Row} {j : Int} {v : Word}

theorem skipped (v : Word) : skips v≤v.length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons t v ih => cases t <;> rw [skips,List.length_cons] <;> omega

theorem At.first (h : At x j v) (a : 0<pop v) :
    Steer.Present (run x 4) (j+548*↑(skips v)+209) false ∧
    ∀i<j+548*↑(skips v)+210,x i=Steer.base i := by
  induction v generalizing j with
  | nil => contradiction
  | cons t v ih =>
    cases t with
    | false =>
      have q := ih h.skip (by simpa [pop] using a)
      rw [skips,show j+548*↑(skips v+1:Nat)=j+548+548*↑(skips v) by omega]
      exact q
    | true =>
      rw [skips,Int.natCast_zero,Int.mul_zero,Int.add_zero]
      exact ⟨h.turn,h.before⟩

theorem At.silent (h : At x j v) (a : pop v=0) (t : Nat) :
    run x t 0=run (Steer.wall 0) t 0 := by
  induction v generalizing j with
  | nil =>
    have := h.phase
    have := h.far
    have w := h.escape.repeat (t/11)
    change Steer.Present (run x (11*(t/11))) (j+109+1*↑(t/11:Nat)) true at w
    rw [show t=11*(t/11)+t%11 by omega,run_add,w.shield _ _ (by omega),Steer.run_wall]
    unfold Steer.wall Steer.base
    congr 2;omega
  | cons b v ih =>
    cases b
    · exact ih h.skip (by simpa [pop] using a)
    simp [pop] at a

theorem report (h : At x 28 v) (a : 0<pop v) :
    ∃t,matchAt x t ∧ t+11≤deadline v := by
  obtain ⟨t,u,q⟩ := arrives (h.first a).1 (by omega)
  exact ⟨4+t,(Steer.Motor.Signal.delay _ _).mpr q,by unfold deadline pin;omega⟩

theorem earliest (h : At x 28 v) (a : 0<pop v) (t : Nat) (e : matchAt x t) :
    pin v≤t+11 := by
  apply Classical.byContradiction
  intro l
  have q (u : Nat) (b : u≤t+11) : run x u 0=run (Steer.wall 0) u 0 := by
    apply light_cone
    intro i _ w
    rw [(h.first a).2 _ (by unfold pin at l;omega),Steer.wall,Int.sub_zero]
  apply plateQuiet 0 t
  unfold matchAt at *
  rwa [q t (by omega),q (t+1) (by omega),q (t+11) (by omega)] at e

theorem alarm (h : At x 28 v) : heard x ↔ 0<pop v := by
  constructor
  · rintro ⟨t,e⟩
    apply Nat.pos_of_ne_zero
    intro a
    apply plateQuiet 0 t
    unfold matchAt at *
    simpa only [h.silent a] using e
  intro a
  obtain ⟨t,e,_⟩ := report h a
  exact ⟨t,e⟩

variable (v : Word) (r : Nat) (h : fits v.length r)
include h

theorem physical : heard (install v r) ↔ ∃i,Triple (Latch.initial P (input v r)) i :=
  (alarm (setup r h)).trans (source v r h).explicit.symm

theorem agreement : heard (install v r) ↔
    ∃i,(mount v r).bit i=true ∧ (mount v r).bit (i+10)=true ∧ (mount v r).bit (i+20)=true :=
  (alarm (setup r h)).trans ((mount v r).answer (source v r h)).symm

theorem predicts (i : Nat) : deadline v<(mount v r).tick i := by
  have g : 548*v.length+144<TrackUniform.stepSize P (input v r) i := by
    rw [TrackUniform.stepSize,TrackUniform.period]
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    rw [TrackTriplet.ticks]
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have z := (TrackUniform.size (input v r)).1
    have p : 548*v.length+144≤(input v r).length := by
      rw [input,List.length_append,block_size];omega
    exact Nat.lt_trans (by omega)
      (Nat.lt_two_pow_self (n:=(TrackUniform.pack (input v r)).length+1))
  have := (mount v r).interval (source v r h) i
  have := skipped v
  unfold deadline pin
  omega



end Rule30.TrackChime.Pulse137
