import Rule30.CompassSirenRepeatTap

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Repeat

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch Panel)
open Retry (scale)

/-- All odd periods admit a modular inverse for every dyadic stride. -/
theorem inverse {L : Nat} (h : L%2=1) (e : Nat) :
    ∃ y, (2^e*y)%L=1%L := by
  induction e with
  | zero => exact ⟨1,rfl⟩
  | succ e ih =>
    obtain ⟨v,a⟩ := ih
    let u := L/2+1
    have z : 2*u=L+1 := by dsimp only [u];omega
    refine ⟨u*v,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_assoc 2,z,Nat.mul_comm (L+1) v,
        ←Nat.mul_assoc,Nat.mul_mod,Nat.add_mod_left,a,←Nat.mul_mod,Nat.one_mul]

theorem choose {L : Nat} (h : L%2=1) (s e r : Nat) :
    ∃ i<L, (s+2^e*i)%L=r%L := by
  have pos : 0<L := by omega
  obtain ⟨y,b⟩ := inverse h e
  let w := r+L-s%L
  have f : s%L+w=r+L := Nat.add_sub_of_le (by have := Nat.mod_lt s pos;omega)
  let i := y*w%L
  have a : 2^e*i%L=w%L := by
    dsimp only [i]
    rw [Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_mod,b,←Nat.mul_mod,Nat.one_mul]
  refine ⟨i,Nat.mod_lt _ pos,?_⟩
  rw [Nat.add_mod,a,Nat.add_mod_mod,f,Nat.add_mod_right]

def date (p : Target) (s j d k : Nat) := s+scale p*delay j d k

theorem stride (p : Target) (s j d : Nat) :
    ∃ e, ∀ k i, date p s j d (k+i)=date p s j d k+2^e*i := by
  obtain ⟨e,a⟩ := Retry.dyadic p
  refine ⟨e+j+5,?_⟩
  intro k i
  rw [date,date,delay,delay,a,Nat.mul_add 32,←Nat.add_assoc,Nat.mul_add,
      Nat.mul_add,←Nat.add_assoc,Nat.pow_add,Nat.pow_add,show 2^5=32 from rfl]
  simp only [Nat.mul_assoc]

/-- Every block of L repeated samples covers every residue, including
after any number of lost opportunities. -/
theorem synchronized {L : Nat} (h : L%2=1) (p : Target) (s j d k r : Nat) :
    ∃ i<L, date p s j d (k+i)%L=r%L := by
  obtain ⟨e,b⟩ := stride p s j d
  obtain ⟨i,l,g⟩ := choose h (date p s j d k) e r
  exact ⟨i,l,by rw [b];exact g⟩

theorem later (p : Target) (s j d k : Nat) : s+k≤date p s j d k := by
  obtain ⟨e,b⟩ := stride p s j d
  have l : k≤2^e*k := by
    simpa using Nat.mul_le_mul_right k (show 1≤2^e from Nat.two_pow_pos _)
  have a : s≤date p s j d 0 := Nat.le_add_right ..
  have := b 0 k
  rw [Nat.zero_add] at this
  omega

end Rule30.Rotor.Front.Pair.Compass.Siren.Repeat
