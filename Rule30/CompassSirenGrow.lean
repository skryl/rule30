import Rule30.CompassSirenWrite

/-!
Consuming a contiguous train of n flags appends a contiguous
train of 2n flags. Everything previously ahead of them leaves
the front in finite time. Repeating gives unbounded bursts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)
open CTS (initial next)

variable (p : Target)

theorem pass (u v : Tape) (j : Nat) :
    ∃ z, after (packet p j (u++v)) (4*u.length)=packet p (j+u.length) (v++z) := by
  induction u generalizing j v with
  | nil => exact ⟨[],by simp [after,iterateSource]⟩
  | cons a u ih =>
    rw [List.cons_append,List.length_cons,show 4*(u.length+1)=4+4*u.length by omega,
      add _ 4,cycle,List.append_assoc,show j+(u.length+1)=j+1+u.length by omega]
    obtain ⟨z,e⟩ := ih (v++write p j a) (j+1)
    exact ⟨write p j a++z,by rw [e,List.append_assoc]⟩

def train (n : Nat) : Tape := List.replicate n none

theorem more (n : Nat) : train (n+1)=none::train n := List.replicate_succ

theorem rear (n : Nat) : train (n+1)=train n++[none] := List.replicate_succ'

theorem expand (n : Nat) (u : Tape) (j : Nat) :
    after (packet p j (train n++u)) (4*n)=packet p (j+n) (u++train (2*n)) := by
  induction n generalizing j u with
  | zero => simp [train,after,iterateSource]
  | succ n ih =>
    rw [more,List.cons_append,show 4*(n+1)=4+4*n by omega,add _ 4,cycle,write,
      List.append_assoc,ih,show j+1+n=j+(n+1) by omega,List.append_assoc,
      show 2*(n+1)=2*n+1+1 by omega,more,more]
    rfl

def AtFront (w : Word) (t n : Nat) :=
  ∃ j v, after (start p w) t=packet p j (train n++v)

theorem renew (w : Word) (t n : Nat) (h : AtFront p w t n) :
    ∃ s≥t+4*n, AtFront p w s (2*n) := by
  obtain ⟨j,v,f⟩ := h
  obtain ⟨z,g⟩ := pass p v (train (2*n)) (j+n)
  refine ⟨t+4*n+4*v.length,by omega,j+n+v.length,z,?_⟩
  rw [add _ (t+4*n),add _ t,f,expand,g]

theorem firstReturn (w : Word) (i : Nat) (h : First p (initial p.prog w) i) :
    ∃ t, 4*i+4≤t ∧ AtFront p w t 1 := by
  obtain ⟨v,_,_,_,_,f⟩ := generated p w i h
  obtain ⟨z,g⟩ := pass p (plain v) [none] (i+1)
  refine ⟨4*i+4+4*(plain v).length,by omega,i+1+(plain v).length,z,?_⟩
  rw [add _ (4*i+4),f,g];rfl

theorem growth (w : Word) (h : Halts next p.marked (initial p.prog w)) (n : Nat) :
    ∃ t≥4*n, AtFront p w t (2^n) := by
  induction n with
  | zero =>
    obtain ⟨i,f⟩ := (earliest ..).mp h
    obtain ⟨t,_,g⟩ := firstReturn p w i f
    exact ⟨t,Nat.zero_le _,g⟩
  | succ n ih =>
    obtain ⟨t,a,g⟩ := ih
    obtain ⟨s,b,f⟩ := renew p w t _ g
    have := Nat.two_pow_pos n
    rw [Nat.pow_succ,Nat.mul_comm (2^n)]
    exact ⟨s,by omega,f⟩

theorem lengthTrain (n : Nat) : (render (train n)).length=4*n := by
  simp [length,train]

theorem rawTrain (n : Nat) : render (train n)=(List.replicate n flag).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [more,render,letter,ih,List.replicate_succ,List.flatten_cons]

theorem unbounded (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
    ∀ n, ∃ t≥4*n, ∃ u : Word,
      (after (start p w) t).tape=(List.replicate (2^n) flag).flatten++u := by
  constructor
  · intro h n
    obtain ⟨t,a,j,v,e⟩ := growth p w h n
    exact ⟨t,a,render v,by rw [e,packet,Seal.state,join,rawTrain]⟩
  intro h
  obtain ⟨t,_,u,f⟩ := h 0
  apply (detects ..).mpr
  refine ⟨t,(test _).mpr ?_⟩
  rw [f]
  exact beacon [] u

end Rule30.Rotor.Front.Pair.Compass.Siren
