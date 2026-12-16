import Rule30.CompassQueueFlareDriftResult

/-! Two passes of the cyclic tag program (0, 01). A complete pair rotates to the rear when it starts at phase zero. Starting at phase one turns each pair into a single zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

def zeros : Nat → Word
  | 0 => []
  | n+1 => false::zeros n

def pairs : Nat → Word
  | 0 => []
  | n+1 => false::true::pairs n

def low (w : Word) : Cfg := ⟨(0:Duet.Phase),w⟩
def high (w : Word) : Cfg := ⟨(1:Duet.Phase),w⟩
def aphase (k : Nat) (w : Word) : Cfg :=
  if k%2=0 then low w else high w
def spin (k : Nat) (w : Word) : Word :=
  if k%2=0 then pairs (k/2) ++ w else true::pairs (k/2) ++ w

def turn (m : Nat) (mark : Word) (k : Nat) :=
  aphase k (spin k (mark ++ pairs (m-(k+1)/2)))
def thin (m k : Nat) :=
  aphase (k+1) (spin k (zeros (m+1-(k+1)/2)))

def Next (c d : Cfg) := ¬CTS.halted c ∧ CTS.next c=d

theorem high_one (w : Word) : CTS.next (high (true::w))=low (w++[false,true]) :=
  Duet.eq_cfg ⟨by apply Fin.ext;change (1+1)%2=0;decide,rfl⟩

theorem high_zero (w : Word) : CTS.next (high (false::w))=low w :=
  Duet.eq_cfg ⟨by apply Fin.ext;change (1+1)%2=0;decide,rfl⟩

theorem zeros_end (n : Nat) : zeros n ++ [false]=zeros (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeros, List.cons_append,ih]; rfl

theorem pairs_end (n : Nat) : pairs n ++ [false,true]=pairs (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,List.cons_append,List.cons_append,ih]; rfl

theorem turn_step (m k : Nat) (w : Word) (h : k<2*m) :
    Next (turn m w (k+1)) (turn m w k) := by
  unfold turn aphase spin
  by_cases e : k%2=0
  · rw [if_neg (by omega : (k+1)%2≠0),if_neg (by omega : (k+1)%2≠0),if_pos e,if_pos e,
      show (k+1)/2=k/2 by omega,List.cons_append]
    refine ⟨(by intro g; cases g),?_⟩
    rw [high_one]
    rw [List.append_assoc,List.append_assoc,pairs_end,
      show m-(k+1+1)/2+1=m-k/2 by omega]
  rw [if_pos (by omega : (k+1)%2=0),if_pos (by omega : (k+1)%2=0),if_neg e,if_neg e,
      show (k+1)/2=k/2+1 by omega,show (k+1+1)/2=k/2+1 by omega,pairs]
  exact ⟨(by intro g; cases g),rfl⟩

theorem thin_step (m k : Nat) (h : k<2*m) :
    Next (thin m (k+1)) (thin m k) := by
  unfold thin aphase spin
  by_cases e : k%2=0
  · rw [if_pos (by omega : (k+1+1)%2=0),if_neg (by omega : (k+1)%2≠0),
      if_neg (by omega : (k+1)%2≠0),if_pos e,
      show (k+1)/2=k/2 by omega,List.cons_append]
    refine ⟨(by intro g; cases g),?_⟩
    change high ((pairs (k/2) ++ zeros (m+1-(k+1+1)/2)) ++ [false])=_
    rw [List.append_assoc,zeros_end,show m+1-(k+1+1)/2+1=m+1-k/2 by omega]
  rw [if_neg (by omega : (k+1+1)%2≠0),if_pos (by omega : (k+1)%2=0),
    if_pos (by omega : (k+1)%2=0),if_neg e,
    show (k+1)/2=k/2+1 by omega,show (k+1+1)/2=k/2+1 by omega,pairs]
  exact ⟨(by intro g; cases g),high_zero _⟩

def steady (m j : Nat) :=
  if j%2=0 then low (pairs (m+1)) else high (true::pairs m)

theorem steady_step (m j : Nat) : Next (steady m j) (steady m (j+1)) := by
  unfold steady
  by_cases e : j%2=0
  · rw [if_pos e,if_neg (by omega)];exact ⟨(by intro g; cases g),rfl⟩
  rw [if_neg e,if_pos (by omega)]
  exact ⟨(by intro g; cases g),(high_one _).trans (congrArg low (pairs_end m))⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan
