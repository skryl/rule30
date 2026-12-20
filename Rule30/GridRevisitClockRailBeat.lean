import Rule30.GridRevisitClockRailTrigger
import Rule30.LampStopQuintDigit

/-!
The last countdown step is visible on a stationary column. At each
positive step the next twelve samples read 100110011000. At zero
the column starts with 1001101, for either marker.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}

def normal (u : Nat) := (0b000110011001 : Nat).testBit (u%12)
def halt (u : Nat) := (0b1011001 : Nat).testBit u
def readBit (w : Trace) : Nat → Bool
  | 0 => (w.headD cold).bit
  | j+1 => (Repeat.manyBits (w.take (j+1)).reverse Digit.word).testBit j

def phaseWord (r : Digit.D) (b : Bool) :=
  (part pulse (Digit.phase r)).reverse ++ Digit.lead r b

theorem samples {w : Trace} (a : 1≤n) (p : Future x n w)
    (h : Window x n 12 Digit.word.testBit) (l : t<w.length) (z : t<12) :
    steps x t (n+t-1)=readBit w t := by
  cases t with
  | zero =>
    cases w with
    | nil => simp at l
    | cons q w =>
      have e := (future_cons.mp p).1
      have f := forward_tick x (n-1) 0
      change (state (push x) (n-1+1)).bit=x (n-1) at f
      rw [show n-1+1=n by omega,e] at f
      exact f.symm
  | succ j =>
    have c : Future x n (w.take (j+1) ++ w.drop (j+1)) := by rwa [List.take_append_drop]
    have g := (Trigger.split c).1
    rw [Future,List.length_take,Nat.min_eq_left (by omega)] at g
    rw [show n+(j+1)-1=n+j by omega]
    change drop (steps x (j+1)) n j=_
    have win : ∀u<12,drop x n u=Digit.word.testBit u := h
    rw [Repeat.before,g,Counter.fillLocalMany win _ j (by omega),Repeat.many_ok]
    rfl

theorem zeroWord (h : Digit.Ready x n 0 r b) :
    Future x n (phaseWord r b) := by
  have q : Future x n (part pulse (Digit.phase r)).reverse := by
    have e : (part pulse (Digit.phase r)).length=Digit.phase r := by
      exact (by decide +kernel : ∀q : Digit.D, (part pulse (Digit.phase q)).length=Digit.phase q) r
    rw [Future,List.length_reverse,List.reverse_reverse,e]
    have a := h.train
    rw [Digit.delay,Nat.mul_zero,Nat.zero_add,Twin.past,
      show Digit.phase r / 15=0 by exact (by decide +kernel : ∀q : Digit.D, Digit.phase q/15=0) r,Twin.train,List.append_nil] at a
    exact a
  apply q.join
  rw [List.length_reverse,show (part pulse (Digit.phase r)).length=Digit.phase r by exact (by decide +kernel : ∀q : Digit.D, (part pulse (Digit.phase q)).length=Digit.phase q) r]
  simpa only [Digit.delay,Nat.mul_zero,Nat.zero_add] using h.mark

theorem start (h : Digit.Ready x n (i+1) r b) : Future x n pulse.reverse := by
  have z := h.train
  let d := Digit.delay i r
  have w : Digit.delay (i+1) r = 15+d := by unfold d Digit.delay;omega
  rw [w,steps_add,past_more,Nat.add_comm 15,Profile.join,reverse_cancel] at z
  rw [show 15%15+d=d by omega] at z
  have e := List.append_inj_right z ((Counter.size _ _ _).trans (past_len h.length d).symm)
  rw [Future,List.reverse_reverse]
  exact e

theorem casesWord : ∀r : Digit.D, ∀b : Bool,
    (r=0 → 7≤(phaseWord r b).length ∧
       ∀j : Fin 7,readBit (phaseWord r b) j.val=halt j.val) ∧
    (r≠0 → 12≤(phaseWord r b).length ∧
       ∀j : Fin 12,readBit (phaseWord r b) j.val=normal j.val) := by
  decide +kernel

theorem free : ∀j : Fin 12,readBit pulse.reverse j.val=normal j.val := by
  decide +kernel

theorem twelve (a : 1≤n) (h : Digit.Ready x n i r b) (w : Window x n 12 Digit.word.testBit)
    (g : 0<5*i+r.val) (l : t<12) : steps x t (n+t-1)=normal t := by
  cases i with
  | zero =>
    obtain ⟨v,u⟩ := (casesWord r b).2 (by intro e;subst r;simp at g)
    exact (samples a (zeroWord h) w (by omega) l).trans (u ⟨t,l⟩)
  | succ i =>
    exact (samples a (start h) w (by change t<15;omega) l).trans (free ⟨t,l⟩)

theorem seven (a : 1≤n) (h : Digit.Ready x n 0 0 b) (w : Window x n 12 Digit.word.testBit)
    (l : t<7) : steps x t (n+t-1)=halt t := by
  obtain ⟨v,u⟩ := (casesWord 0 b).1 rfl
  exact (samples a (zeroWord h) w (by omega) (by omega)).trans (u ⟨t,l⟩)

end Rule30.Grid.Revisit.ClockRail.Beat
