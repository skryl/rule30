import Rule30.TrackChimeAnswerTape

namespace Rule30.TrackChime.Answer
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
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! A nonzero signed imbalance shifts the only possible
persistent pulse off its eventual halving grid. -/

open Pulse137 (EmptyLane halve_lane extinction)

theorem sole (v : Stream) (r : Nat) (h : fits v.length r) :
    Lane (tape v r) (target v r) := by
  intro i a b
  by_cases l : i<(stem v r).length
  · rw [tape,List.getElem?_append_left (by rw [List.length_append];omega),
      List.getElem?_append_left l,clean _ _ _ l a] at b
    contradiction
  have u : i<amount v r := by
    rw [←tape_size v r h]
    apply Classical.byContradiction
    intro q
    rw [List.getElem?_eq_none (by omega)] at b
    contradiction
  rw [stem,List.length_cons,List.length_append] at l
  rw [suffix _ _ h _ (by omega) u] at b
  exact of_decide_eq_true (Option.some.inj b)


theorem stop (v : Word) (r d e : Nat) (l : Lane v (274*2^r+d-e))
    (w : v.length=547*2^r+d-e) (h : d≠e) (p : d<2^r) (t : e<2^r) : Terminal v := by
  induction r generalizing v d e with
  | zero => rw [Nat.pow_zero] at p t;omega
  | succ r ih =>
    rw [Nat.pow_succ] at p t l w
    by_cases a : d%2=e%2
    · have z : Lane (thin v) (274*2^r+d/2-e/2) := by
        intro i j u
        have := halve_lane v _ l i j u
        omega
      obtain ⟨k,q⟩ := ih _ _ _ z (by rw [thin_length];omega) (by omega)
        (by omega) (by omega)
      refine ⟨1+k,?_⟩
      rw [Machine.advance,Machine.state,Machine.state,M,Latch.halve,
        decide_eq_false (by omega : ¬v.length%2=1),←M,q]
    have z : EmptyLane (thin v) := by
      intro i j u
      have := halve_lane v _ l i j u
      omega
    obtain ⟨k,q⟩ := extinction (decide (v.length%2=1)) _ (by rw [thin_length];omega) z
    refine ⟨1+k,?_⟩
    rw [Machine.advance,Machine.state,Machine.state,M,Latch.halve,←M,q]
    rfl

theorem dies (v : Stream) (r : Nat) (h : fits v.length r) (e : up v≠down v) :
    Terminal (input v r) := by
  obtain ⟨j,u⟩ := stop (tape v r) r (137*up v) (137*down v) (sole v r h)
    (tape_size v r h) (by omega) (bound v r h).1 (bound v r h).2
  refine ⟨2+j,?_⟩
  rw [Machine.advance,first,u]

end Rule30.TrackChime.Answer
