import Rule30.TrackChimeFanInDelay

namespace Rule30.TrackChime.Fuse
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

/-! A fixed 33-bit payload admits an exact live two-cycle.
Moving a sentinel left by any positive amount smaller than the
common dyadic scale instead forces erasure. -/

def P : Word := Z 31 ++ [true,false]
def bank : Word := P ++ [false]
def seed : Word := Z 42 ++ [true,false,false]
def Terminal (w : Word) := ∃i,((Latch.machine P).state (false,w) i).2.length=1
def Safe (s : State) := ∀i,((Latch.machine P).state s i).2.length≠1

theorem back {s : State} {k : Nat}
    (l : 2^(k-1)<s.2.length) (f : Safe ((Latch.machine P).state s k)) : Safe s := by
  intro i h
  by_cases a : i<k
  · have v := Latch.wide P s i
    rw [h,Nat.mul_one] at v
    have := Nat.pow_le_pow_right (by decide : 0<2) (show i≤k-1 by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [Machine.advance] at h
  exact f j h

theorem forever : Safe (false,seed) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | i+2 =>
      rw [Nat.add_comm,Machine.advance,
        show (Latch.machine P).state (false,seed) 2=(false,seed) by decide +kernel]
      exact ih i (by omega)

theorem exactSeed (w : Word) (l : Spike w 45 42) : w=seed := by
  have ok : ∀i : Fin 45,seed[i.val]?=some (decide (i.val=42)) := by decide +kernel
  apply List.ext_getElem?
  intro i
  by_cases t : i<45
  · rw [l.2 _ t,ok ⟨i,t⟩]
  rw [List.getElem?_eq_none (by rw [l.1];omega),
    List.getElem?_eq_none (by change 45≤i;omega)]

theorem live (w : Word) (r : Nat) (l : Spike w (45*2^r) (42*2^r)) : Safe (false,w) := by
  have p := Nat.two_pow_pos r
  have a : (Latch.machine P).state (false,w) r=(false,pick (2^r) 0 w) :=
    (Latch.Silence.selected_at P w r 45 (by rw [l.1,Nat.mul_comm])).1
  have e : Spike (pick (2^r) 0 w) 45 42 := by
    constructor
    · exact pick_length_of_dvd p p w l.1 (Nat.dvd_mul_left _ _) |>.trans
        (Nat.mul_div_cancel _ p)
    intro i t
    rw [pick_at_of_pos p,Nat.add_zero,l.2 _
      (by rw [Nat.mul_comm 45];exact Nat.mul_lt_mul_of_pos_left t p),Nat.mul_comm 42]
    congr 1
    exact decide_eq_decide.mpr ⟨Nat.eq_of_mul_eq_mul_left p,fun q => by rw [q]⟩
  apply back (k:=r)
  · change 2^(r-1)<w.length
    have := Nat.pow_le_pow_right (by decide : 0<2) (show r-1≤r by omega)
    rw [l.1];omega
  rw [a,exactSeed _ e]
  exact forever

theorem caught (w : Word) (n j : Nat) (l : Spike w n j) (e : j%2=1)
    (u : 0<n) : Terminal w := by
  obtain ⟨k,q⟩ := Latch.converge P (decide (n%2=1)) ((n+1)/2) (by omega)
  refine ⟨1+k,?_⟩
  rw [Machine.advance,Machine.state,Machine.state,Latch.halve,l.1,FanIn.erase _ _ _ l e,q]
  rfl

theorem stop (w : Word) (r d : Nat) (l : Spike w (45*2^r-d) (42*2^r-d))
    (h : 0<d) (t : d<2^r) : Terminal w := by
  induction r generalizing w d with
  | zero => rw [Nat.pow_zero] at t;omega
  | succ r ih =>
    rw [Nat.pow_succ] at t l
    by_cases a : d%2=1
    · exact caught _ _ _ l (by omega) (by omega)
    have q : Spike (thin w) (45*2^r-d/2) (42*2^r-d/2) := by
      apply FanIn.cut
      rw [show 2*(45*2^r-d/2)=45*(2^r*2)-d by omega,
        show 2*(42*2^r-d/2)=42*(2^r*2)-d by omega]
      exact l
    obtain ⟨k,e⟩ := ih _ _ q (by omega) (by omega)
    refine ⟨1+k,?_⟩
    rw [Machine.advance,Machine.state,Machine.state,Latch.halve,l.1,
      decide_eq_false (by omega : ¬(45*(2^r*2)-d)%2=1),e]

end Rule30.TrackChime.Fuse
