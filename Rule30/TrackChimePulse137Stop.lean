import Rule30.TrackChimePulse137Tape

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

/-! In the active case the trailing pulse moves to an odd
position while phase zero is still selected. No other high is in
its residue class. The general extinction theorem then applies. -/

def Lane (v : Word) (j : Nat) :=
  ∀i : Nat,i%137=0 → v[i]?=some true → i=j
def Terminal (v : Word) := ∃i,(M.state (false,v) i).2.length=1

theorem sole (v : Word) (r : Nat) (h : fits v.length r) :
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

theorem halve_lane (v : Word) (j : Nat) (a : Lane v j) (i : Nat) (e : i%137=0)
    (u : (thin v)[i]?=some true) : 2*i=j := by
  rw [thin_at] at u
  exact a _ (by omega) u

theorem stop (v : Word) (r d : Nat) (l : Lane v (274*2^r+d))
    (w : v.length=547*2^r+d) (h : 0<d) (t : d<2^r) : Terminal v := by
  induction r generalizing v d with
  | zero => rw [Nat.pow_zero] at t;omega
  | succ r ih =>
    rw [Nat.pow_succ] at t l w
    by_cases a : d%2=1
    · have z : EmptyLane (thin v) := by
        intro i e u
        have := halve_lane v _ l i e u
        omega
      obtain ⟨k,q⟩ := extinction (decide (v.length%2=1)) _ (by rw [thin_length];omega) z
      refine ⟨1+k,?_⟩
      rw [Machine.advance,Machine.state,Machine.state,show M=Latch.machine P from rfl,
        Latch.halve,←M,q]
      rfl
    have z : Lane (thin v) (274*2^r+d/2) := by
      intro i e u
      have := halve_lane v _ l i e u
      omega
    obtain ⟨k,q⟩ := ih _ _ z (by rw [thin_length];omega) (by omega) (by omega)
    refine ⟨1+k,?_⟩
    rw [Machine.advance,Machine.state,Machine.state,M,Latch.halve,
      decide_eq_false (by omega : ¬v.length%2=1),←M,q]

theorem active (v : Word) (r : Nat) (h : fits v.length r) (e : 0<pop v) :
    Terminal (input v r) := by
  obtain ⟨j,u⟩ := stop (tape v r) r (137*pop v) (sole v r h) (tape_size v r h)
    (by omega) (bound v r h)
  refine ⟨2+j,?_⟩
  rw [Machine.advance,first,u]

end Rule30.TrackChime.Pulse137
