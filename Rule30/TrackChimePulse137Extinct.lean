import Rule30.TrackChimePulse137Drift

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

/-! A sufficient termination condition on arbitrary nonempty
words in either phase. The recursion follows one real sweep. -/

theorem extinction (p : Bool) (v : Word) (g : 0<v.length) (h : EmptyLane v) :
    ∃k,M.state (p,v) k=(false,[false]) := by
  by_cases l : pop v=0
  · have e := Latch.converge P p v.length g
    exact (congrArg (fun u => ∃k,M.state (p,u) k=(false,[false])) (no_set _ l)).mpr e
  have a : 0<(M.turn (p,v)).2.length := by
    have b : v.length≤2*(M.turn (p,v)).2.length := Latch.retain P (p,v)
    omega
  obtain ⟨k,u⟩ := extinction _ _ a (carries p v h)
  refine ⟨1+k,?_⟩
  rw [Machine.advance,Machine.state,Machine.state]
  exact u
termination_by (pop v,(skew v).natAbs,(bias p v).natAbs)
decreasing_by
  have u := (account p v).2.1
  rcases Nat.lt_or_eq_of_le u with q|q
  · exact Prod.Lex.left _ _ q
  rw [q]
  apply Prod.Lex.right
  rcases rest p v q (by omega) h with r|⟨r,t⟩
  · exact Prod.Lex.left _ _ r
  rw [r]
  exact Prod.Lex.right _ t

end Rule30.TrackChime.Pulse137
