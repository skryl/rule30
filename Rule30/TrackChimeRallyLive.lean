import Rule30.TrackChimeRallyFit

namespace Rule30.TrackChime.Rally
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

/-! For the base width the second sweep selects a live
two-cycle. For the width increment three the very first selection
already has a power-of-two length and reaches a singleton. -/

def Safe (s : State) := ∀i,((Latch.machine U).state s i).2.length≠1

theorem back {s : State} {k : Nat}
    (l : 2^(k-1)<s.2.length) (f : Safe ((Latch.machine U).state s k)) : Safe s := by
  intro i h
  by_cases a : i<k
  · have v := Latch.wide U s i
    rw [h,Nat.mul_one] at v
    have := Nat.pow_le_pow_right (by decide : 0<2) (show i≤k-1 by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [Machine.advance] at h
  exact f j h

def unit : State := (false,[false,false,true,false,false])

theorem forever : Safe unit := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | i+2 =>
      rw [Nat.add_comm,Machine.advance,show (Latch.machine U).state unit 2=unit from rfl]
      exact ih i (by omega)

theorem reduce (v : Word) (m : Nat) (s : v.length=5*S m)
    (t : v[2*S m]?=some true) : Safe (false,v) := by
  have p : 0<S m := Nat.two_pow_pos _
  have e : 2^(2*m+2)=4*S m ∧ 2^(2*m+1)=2*S m := by
    rw [Nat.pow_add,Nat.pow_add,S];omega
  have f : v.length%2^(2*m+2)=2^(2*m) := by
    rw [e.1];change _=S m
    rw [s,show 5*S m=S m+4*S m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have g : pick (4*S m) (2*S m) v=[true] := by
    apply List.ext_getElem?
    intro k
    rw [pick_at_of_pos (show 0<4*S m by omega)]
    cases k with
    | zero => rw [Nat.mul_zero,Nat.zero_add,t];rfl
    | succ k =>
      rw [List.getElem?_eq_none (by rw [Nat.mul_succ];omega),List.getElem?_eq_none (by simp)]
  apply back (k:=2*m+2)
  · change 2^(2*m+1)<v.length
    rw [e.2];omega
  rw [Latch.selected _ _ _ f,Select,e.1,e.2,g]
  exact forever

theorem stable (x : Word) (m : Nat) (h : Room x m) :
    Safe (false,output (x++route x m)) := by
  have := side x m h
  apply back (k:=2)
  · change 2<(output (x++route x m)).length
    rw [width x m h];omega
  rw [selected _ (by rw [width x m h];omega)]
  exact reduce _ m (wide x m h) (marked x m h)

theorem short (m : Nat) (w : Word) (e : w.length=8*S m) :
    ((Latch.machine U).state (false,w) (2*m+3)).2.length=1 := by
  have a : w.length=2^(2*m+3)*1 := by rw [e,Nat.pow_add,S];omega
  rw [(Latch.Silence.selected_at U w _ 1 a).1]
  change (pick _ _ w).length=1
  rw [pick_length,a,Nat.mul_one]
  exact Nat.div_eq_of_lt_le (by have := Nat.two_pow_pos (2*m+3);omega)
    (by have := Nat.two_pow_pos (2*m+3);omega)

theorem padded (x : Word) (m : Nat) (h : Room x m) :
    (x++route x m).length%3=1 := by
  have v := width x m h
  have := side x m h
  have := residue m
  have := size (x++route x m)
  rw [output,List.length_cons] at v
  omega

end Rule30.TrackChime.Rally
