import Rule30.TrackChimeFanInIndependent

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

/-! Each initial site is a constant or a function of one
input bit. The alarm has no single initial cell that can serve
as a precomputed answer on this family. -/

theorem command_point (n m r : Nat) : Pointwise n (command m r) := by
  let z := Z (S m-(output (sel (Rally.strip (List.replicate n .off)))).length)
  let t := Z (gap (S m) (S r) n)
  have a : Pointwise n (repeated (S m)) :=
    Pointwise.expand n _ _ (fun _ => List.length_replicate)
  apply (((((Pointwise.const n z).append a).append (Pointwise.const n t)).append
    (Pointwise.const n [true])).append (Pointwise.const n (Z (ending (S m) (S r))))).same
  intro v e
  rw [layout,e]

theorem input_point (n m r : Nat) : Pointwise n (input m r) :=
  (front_point n).append ((command_point n m r).comp (spread_point _))

theorem independent (n m r : Nat) (h : Size n m r) (i : Int) :
    ∃j : Nat,∀v w : Word,v.length=n → w.length=n →
      v[j]?=w[j]? → install m r v i=install m r w i := by
  by_cases l : i<15
  · exact ⟨0,fun v w _ _ _ => by rw [install,install,if_pos l,if_pos l]⟩
  have g := (Pointwise.const n Rally.lead).append
    ((input_point n m r).append (Pointwise.const n Rally.trailer))
  obtain ⟨j,e⟩ := g.bit (i-15).toNat
  refine ⟨j,?_⟩
  intro v w a b q
  rw [install,install,if_neg l,if_neg l,show i-15=↑(i-15).toNat by omega,
    literal _ _ _ (by rw [a];exact h),literal _ _ _ (by rw [b];exact h),
    e v w a b q]

theorem none (n : Nat) : pop (Z n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Z,List.replicate_succ,pop,←Z,ih];rfl

theorem alternative (n j : Nat) : ∃v : Word,v.length=n+2 ∧
    0<3*pop v ∧ v[j]?=(Z (n+2))[j]? := by
  cases j with
  | zero =>
    refine ⟨false :: true :: Z n,by rw [List.length_cons,List.length_cons,Z_length],?_,?_⟩
    · rw [pop,pop,none];decide
    rw [Z,Z,List.replicate_succ];rfl
  | succ j =>
    refine ⟨true :: Z (n+1),by rw [List.length_cons,Z_length],?_,?_⟩
    · rw [pop,none];decide
    rw [Z,Z,List.replicate_succ (n:=n+1)];rfl

theorem two_answers (n m r : Nat) (h : Size (n+2) m r) (i : Int) :
    ∃v : Word,v.length=n+2 ∧ install m r v i=install m r (Z (n+2)) i ∧
      Terminal (input m r v) ∧ ¬Terminal (input m r (Z (n+2))) := by
  obtain ⟨j,q⟩ := independent _ _ _ h i
  obtain ⟨v,l,t,z⟩ := alternative n j
  refine ⟨v,l,q _ _ l (Z_length _) z,?_,?_⟩
  · exact (exact_input _ _ _ (by rw [l];exact h)).mpr t
  rw [exact_input _ _ _ (by rw [Z_length];exact h),none];decide

end Rule30.TrackChime.FanIn
