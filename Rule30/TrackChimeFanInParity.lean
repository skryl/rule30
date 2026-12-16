import Rule30.TrackChimeRallyProtocol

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

/-! A one-bit sentinel encodes the population test. After
halving, the extra width d and sentinel displacement d halve
together. The first odd d erases the only surviving one. -/

def Spike (w : Word) (n j : Nat) :=
  w.length=n ∧ ∀i<n,w[i]?=some (decide (i=j))

def Terminal (w : Word) := ∃i,((Latch.machine U).state (false,w) i).2.length=1

theorem cut (w : Word) (n j : Nat) (l : Spike w (2*n) (2*j)) :
    Spike (thin w) n j := by
  constructor
  · rw [thin_length,l.1];omega
  intro i u
  rw [thin_at,l.2 _ (by omega)]
  congr 1;exact decide_eq_decide.mpr (by omega)

theorem erase (w : Word) (n j : Nat) (l : Spike w n j) (e : j%2=1) :
    thin w=Z ((n+1)/2) := by
  apply List.ext_getElem?
  intro i
  by_cases r : 2*i<n
  · rw [thin_at,l.2 _ r,decide_eq_false (by omega : ¬2*i=j),
      Z,List.getElem?_replicate,if_pos (by omega)]
  rw [List.getElem?_eq_none (by rw [thin_length,l.1];omega),
    List.getElem?_eq_none (by rw [Z_length];omega)]

theorem caught (w : Word) (n j : Nat) (l : Spike w n j) (e : j%2=1)
    (u : 0<n) : Terminal w := by
  obtain ⟨k,q⟩ := Latch.converge U (decide (n%2=1)) ((n+1)/2) (by omega)
  refine ⟨1+k,?_⟩
  rw [Machine.advance,Machine.state,Machine.state,Latch.halve,l.1,erase _ _ _ l e,q]
  rfl

theorem positive (w : Word) (r d : Nat) (l : Spike w (5*2^r+d) (2*2^r+d))
    (h : 0<d) (t : d<2^r) : Terminal w := by
  induction r generalizing w d with
  | zero => rw [Nat.pow_zero] at t;omega
  | succ r ih =>
    rw [Nat.pow_succ] at t l
    by_cases a : d%2=1
    · exact caught _ _ _ l (by omega) (by omega)
    have q : Spike (thin w) (5*2^r+d/2) (2*2^r+d/2) := by
      apply cut
      rw [show 2*(5*2^r+d/2)=5*(2^r*2)+d by omega,
        show 2*(2*2^r+d/2)=2*(2^r*2)+d by omega]
      exact l
    obtain ⟨k,e⟩ := ih _ _ q (by omega) (by omega)
    refine ⟨1+k,?_⟩
    rw [Machine.advance,Machine.state,Machine.state,Latch.halve,l.1,
      decide_eq_false (by omega : ¬(5*(2^r*2)+d)%2=1),e]

theorem check (w : Word) (r d : Nat) (l : Spike w (5*S r+d) (2*S r+d))
    (t : d<S r) : Terminal w ↔ 0<d := by
  constructor
  · rintro ⟨i,e⟩
    apply Nat.pos_of_ne_zero
    rintro rfl
    have f := Rally.reduce w r l.1 ((l.2 (2*S r) (by omega)).trans (by simp))
    exact f i e
  exact fun p => positive w (2*r) d l p t

end Rule30.TrackChime.FanIn
