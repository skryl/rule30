import Rule30.DoubleRelayBobbinTrackQuietAnchor

/-! An X generation begins with 10 or 01, while an empty generation
presents 00. One calibrated ray is high on 00 and low on both letters. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
open HiddenTile.Ivy
open Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def color (k i : Nat) := clock.row (2^(k+1)*i) (clock.tap (k+2))
def shift (k : Nat) := if color k 1 then 2 else 3
def offset (k : Nat) := if color k 1 then 1 else 3

theorem flip (k i : Nat) : color k (i+2)= !color k i := by
  rw [color,color,Nat.mul_add,←Nat.pow_succ]
  exact Bool.eq_not_of_ne (clock.front _ _).1

theorem reprise (k i r : Nat) : color k (i+4*r)=color k i := by
  rw [color,color,Nat.mul_add,←Nat.mul_assoc,show 4=2^2 by decide,←Nat.pow_add]
  exact clock.periodic _ _ _ _ (clock.decreasing (by omega))

theorem palette (k : Nat) :
    color k (shift k)=true ∧ color k (shift k+1)=false ∧ color k (shift k+2)=false := by
  have z : color k 0=false := by
    rw [color,Nat.mul_zero,clock.zero]
    exact reference (k+1)
  have a := flip k 0
  have b := flip k 1
  have d := flip k 2
  have e := flip k 3
  cases h : color k 1 <;> simp [shift,h] at * <;> simp_all

theorem paint (k : Nat) (u : Word) :
    color k (shift k+number (Weave.input u))=decide (u=[]) := by
  obtain ⟨a,b,c⟩ := palette k
  cases u with
  | nil => exact a
  | cons x u =>
    rw [head_byte,←Nat.add_assoc,
      show 256*number (Weave.input u)=4*(64*number (Weave.input u)) by omega,reprise]
    cases x
    · exact b
    exact c

def time (k : Nat) (s : Hands) (r : Nat) := s.elapsed+2^k*(offset k+8*r)
def value (x : Row) (k : Nat) (s : Hands) (r : Nat) :=
  ray x (k+1) (time k s r)

theorem address {k : Nat} {w u : Word} {s : Hands} (h : synced w u k s) (r : Nat) :
    age 0 w+time k s r=2^(k+1)*(shift k+number u+4*r) := by
  rw [time,←Nat.add_assoc,h.1,age,Nat.pow_succ,←Nat.mul_add,Nat.mul_assoc]
  congr 1
  cases a : color k 1 <;> simp [shift,offset,a] <;> omega

theorem read_x {k : Nat} {w u : Word} {s : Hands} (h : synced w (Weave.input u) k s)
    (r : Nat) : value (board w) k s r=decide (u=[]) := by
  rw [←paint k u,←reprise k _ r,color,←address h,clock.add,
    show clock.P=1 by rfl,Nat.one_mul]
  rfl

def visit (p : CTS.Program) (m : Nat) (x : Row) (j : Nat) := index p m x (2*j)

def date (p : CTS.Program) (m : Nat) (x : Row) (j r : Nat) :=
  let k := visit p m x j
  time k (hands p m x k) r

def pulse (p : CTS.Program) (m : Nat) (x : Row) (j r : Nat) :=
  ray x (visit p m x j+1) (date p m x j r)

theorem exact_x (c : Weave.Table) (w : Word) (j r : Nat) :
    pulse (Weave.program c) (Weave.input w).length (board (Weave.input w)) j r =
      decide ((Weave.state c (false,w) j).2=[]) := by
  have h := aligned (Weave.program c) (Weave.input w)
    (arrival (Weave.program c) (Weave.input w) (2*j))
  rw [at_round] at h
  exact read_x h r

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
