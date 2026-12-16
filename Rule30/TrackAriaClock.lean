import Rule30.TrackAriaListener

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

open TrackChorus (A)

def Z (P : CTS.Program) (u : Word) (k : Nat) := launch (6*k) (line P u k)

theorem scale (P : CTS.Program) (u : Word) (k : Nat) :
    Z P u k=2^(3*k)*A P u k := by
  rw [Z,A,Queue.formula,Queue.formula,←Nat.mul_assoc,←Nat.pow_add]
  rw [show 3*k+3*k=6*k by omega]

theorem regular (P : CTS.Program) (u : Word) : Regular (Z P u) := by
  constructor
  · intro k
    rw [Z,Queue.formula,rank]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  intro k
  have a := TrackChorus.growth P u k
  have w := Nat.two_pow_pos (3*k)
  rw [scale,scale,Nat.mul_succ,Nat.pow_add,show (2:Nat)^3=8 by decide,
    ←Nat.mul_assoc,Nat.mul_comm 8]
  exact Nat.mul_le_mul_left _ (by omega)

theorem enough (P : CTS.Program) (u : Word) (k : Nat) :
    5*period k≤beginAt (Z P u k) ∨ line P u k=[] := by
  by_cases e : line P u k=[]
  · exact Or.inr e
  obtain ⟨b,t,y⟩ := List.exists_cons_of_ne_nil e
  rw [beginAt,Z,y,Queue.formula,Queue.body,period,rank,Nat.mul_left_comm 5 S,
      Nat.mul_comm 5]
  exact Or.inl (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

theorem fraction (u : Word) : 7*body u+6≤6*2^(3*u.length) := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [Queue.body,List.length_cons,Nat.mul_succ,Nat.pow_add,show (2:Nat)^3=8 by decide]
    cases b <;> simp [Bool.toNat] <;> omega

theorem ceiling (k : Nat) {u : Word} (v : u≠[]) :
    8*launch (6*k) u≤7*2^(limit (6*k) u) := by
  have a := fraction u
  have b : 8≤2^(3*u.length) := Nat.pow_le_pow_right (by decide : 0<2)
    (show 3≤3*u.length by have := List.length_pos_iff.mpr v;omega)
  rw [Queue.formula,Queue.limit,Nat.pow_add,Nat.mul_left_comm 8,
    Nat.mul_left_comm 7]
  exact Nat.mul_le_mul_left _ (by omega)

theorem wide (k : Nat) : 8*blockTime≤period k :=
  Nat.le_trans (by decide : 8*blockTime≤S) (Nat.le_mul_of_pos_right _ (positive k))

theorem multiple (k : Nat) : blockTime∣period k :=
  Nat.dvd_trans (Nat.dvd_mul_left _ (7*2^40)) (Nat.dvd_mul_right S _)

theorem clear {P : CTS.Program} {u : Word} (q : Ongoing P u) (k t : Nat)
    (a : period k≤t) (b : t≤4*period k) : receive (Z P u) t=false := by
  rw [Bool.eq_false_iff]
  intro y
  simp only [receive,List.any_eq_true,List.mem_range,issued] at y
  obtain ⟨j,_,i,g,e⟩ := y
  subst t
  rw [Strike.date,point _ _ g] at a b
  obtain ⟨y,f⟩ := bounds ((regular P u).floor j) (eitherDate j _ i)
  by_cases h : limit (6*j) (line P u j)≤6*k
  · have w : 8*Z P u j≤7*rank k := Nat.le_trans (ceiling j (q j))
      (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide) h))
    simp only [beginAt,period,S,blockTime] at a f
    omega
  have l : 6*k+3≤limit (6*j) (line P u j) := by
    unfold Queue.limit at *;omega
  have m := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [Nat.pow_add,show (2:Nat)^3=8 by decide] at m
  have n : 2^(limit (6*j) (line P u j))<2*Z P u j := (TrackNeedle.full ..).1
  simp only [beginAt,period,rank,S,blockTime] at b y
  omega

end Rule30.TrackAria
