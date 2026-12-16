import Rule30.TrackChimeFanInEncoding

namespace Rule30.TrackChime.FanIn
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
open Rally (U bank S Room encode output sel train spread retries)

/-! All subsets, including the empty subset, use exactly
the same detector on a common pair of exterior words. -/

open Steer.Motor.Signal (matchAt heard)
open Rally (pin deadline)

variable (m r : Nat) (v : Word)

theorem address (i : Nat) (l : i<v.length) :
    (front v)[548*i+78]?=v[i]? ∧
    (front v)[548*i+438]?=(v[i]?).map (!·) := by
  induction v generalizing i with
  | nil => contradiction
  | cons t v ih =>
    rw [front,retries,List.map_cons,Rally.strip,←retries,←front]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [Rally.tile_size];decide),
        List.getElem?_append_left (by rw [Rally.tile_size];decide),Rally.tile,
        List.getElem?_ofFn,List.getElem?_ofFn,dif_pos (by decide),dif_pos (by decide)]
      cases t <;> constructor <;> rfl
    | succ i =>
      rw [List.getElem?_append_right (by rw [Rally.tile_size,Nat.mul_succ];omega),
        List.getElem?_append_right (by rw [Rally.tile_size,Nat.mul_succ];omega),
        Rally.tile_size,Nat.mul_succ,
        show 548*i+548+78-548=548*i+78 by omega,
        show 548*i+548+438-548=548*i+438 by omega]
      exact ih i (by rw [List.length_cons] at l;omega)

theorem pins (h : Size v.length m r) (i : Nat) (l : i<v.length) :
    install m r v (101+548*↑i)=v[i] ∧
    install m r v (461+548*↑i)= !v[i] := by
  have a := address v i l
  rw [show (101:Int)+548*↑i=23+↑(548*i+78:Nat) by omega,
    show (461:Int)+548*↑i=23+↑(548*i+438:Nat) by omega,
    expose _ _ _ h _ (by rw [front_length];omega),
    expose _ _ _ h _ (by rw [front_length];omega),
    a.1,a.2,List.getElem?_eq_getElem l]
  exact ⟨rfl,rfl⟩

theorem alarm (h : Size v.length m r) : heard (install m r v) ↔ 0<pop v := by
  rw [Rally.alarm (setup _ _ _ h),any];omega

theorem quiet (h : Size v.length m r) (q : pop v=0) (t : Nat) :
    run (install m r v) t 0=run (Steer.wall 0) t 0 := by
  apply (setup m r v h).silent _ t
  apply Bool.eq_false_iff.mpr
  rw [Ne,any,q];decide

theorem bounded_alarm (h : Size v.length m r) (q : 0<pop v) :
    ∃t,matchAt (install m r v) t ∧ pin (retries v)≤t+11 ∧ t+11≤deadline (retries v) := by
  have e := (any v).mpr (by omega)
  have f := setup m r v h
  obtain ⟨t,u,l⟩ := Rally.report f e
  exact ⟨t,u,Rally.earliest f e t u,l⟩

theorem terminal (h : Size v.length m r) :
    heard (install m r v) ↔ Terminal (input m r v) := by
  rw [alarm _ _ _ h,exact_input _ _ _ h];omega

theorem physical (h : Size v.length m r) :
    heard (install m r v) ↔ ∃i,Triple (Latch.initial U (input m r v)) i :=
  (Rally.alarm (setup m r v h)).trans (source m r v h).explicit.symm

theorem agreement (h : Size v.length m r) :
    heard (install m r v) ↔
      ∃i,(mount m r v).bit i=true ∧ (mount m r v).bit (i+10)=true ∧
        (mount m r v).bit (i+20)=true :=
  (Rally.alarm (setup m r v h)).trans ((mount m r v).answer (source m r v h)).symm

theorem predicts (h : Size v.length m r) (i : Nat) :
    deadline (retries v)<(mount m r v).tick i := by
  have g : 548*v.length+560<TrackUniform.stepSize U (input m r v) i := by
    rw [TrackUniform.stepSize,TrackUniform.period]
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    rw [TrackTriplet.ticks]
    apply Nat.lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have z := (TrackUniform.size (input m r v)).1
    have p : 548*v.length+560≤(input m r v).length := by
      rw [input,List.length_append,front_length];omega
    exact Nat.lt_trans (by omega)
      (Nat.lt_two_pow_self (n:=(TrackUniform.pack (input m r v)).length+1))
  have := (mount m r v).interval (source m r v h) i
  have j := Rally.skipped (retries v)
  rw [show (retries v).length=v.length by rw [retries,List.length_map]] at j
  unfold deadline pin
  omega

end Rule30.TrackChime.FanIn
