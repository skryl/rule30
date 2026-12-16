import Rule30.QueueVetoCargoSource

/-! The generated read is large enough to dominate the
remaining drain. Two inert input slots let both costs avoid the
factor 13 without changing any emitted symbol. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

variable (w : Word) (b s t : Bool)

def finalAge := age (count w.length) (payload w b)
def price := finalAge w b-age 0 (raw w b s t)

theorem bounds :
    age 0 (raw w b s t)+2^rank w.length≤finalAge w b ∧
    finalAge w b≤5*2^rank w.length := by
  have e := (Queue.Binary.bounds (raw w b s t)).2
  rw [total,Nat.pow_succ] at e
  have h := Queue.Binary.bounds (payload w b)
  rw [length,Nat.pow_succ] at h
  let k := count w.length
  let l := size w.length
  have g : 16≤2^l := Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold l size;omega : 4≤l)
  have a := Nat.mul_le_mul_left (2^k) h.1
  have z := Nat.mul_le_mul_left (2^k) h.2
  have q := Nat.mul_le_mul_left (2^k) g
  have p : 0<2^k := Nat.two_pow_pos _
  unfold k l at *
  rw [Nat.mul_add,Nat.mul_one] at a
  rw [Nat.mul_add,←Nat.mul_assoc] at z
  rw [age,Nat.pow_zero,Nat.one_mul,finalAge,age,Nat.mul_add,
    Nat.mul_left_comm (2^count w.length) 2,rank,Nat.pow_add]
  omega

theorem exactCost : age 0 (raw w b s t)+price w b s t=finalAge w b :=
  Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) (bounds w b s t).1)

theorem range :
    2^rank w.length≤price w b s t ∧ price w b s t≤5*2^rank w.length := by
  have := bounds w b s t
  rw [price]
  omega

theorem odd : price w b s t%2=1 := by
  have e := exactCost w b s t
  rw [age,Nat.pow_zero,Nat.one_mul,finalAge,age,count,size,
    show 4*(4*w.length+4)=4*(4*w.length+4)-1+1 by omega,Nat.pow_succ',
    Nat.mul_assoc 2] at e
  omega

private theorem initial :
    age 0 (raw w b s t) =
    age 0 (raw w b false false)+8*s.toNat+128*t.toNat := by
  cases s <;> cases t <;>
    simp [age,raw,Queue.Binary.appended,cell,body,Bool.toNat] <;> omega

theorem saved :
    price w b s t+8*s.toNat+128*t.toNat=price w b false false := by
  have u := exactCost w b s t
  rw [initial] at u
  have := exactCost w b false false
  omega

def okay (s t : Bool) :=
  price w false s t%13≠0 ∧ price w true s t%13≠0

instance (s t : Bool) : Decidable (okay w s t) := by unfold okay;infer_instance

def trim : Bool × Bool :=
  if okay w false false then (false,false) else
    if okay w true false then (true,false) else (false,true)

theorem available : okay w (trim w).1 (trim w).2 := by
  rw [trim]
  split
  · assumption
  split
  · assumption
  have u := saved w false true false
  have v := saved w true true false
  have h := saved w false false true
  have g := saved w true false true
  simp only [okay,Bool.toNat_true,Bool.toNat_false] at *
  omega

def input := raw w b (trim w).1 (trim w).2
def bill := price w b (trim w).1 (trim w).2

theorem regular : bill w b%2=1 ∧ bill w b%13≠0 := by
  refine ⟨odd ..,?_⟩
  cases b
  · exact (available w).1
  exact (available w).2

end Rule30.QueueVeto.Cargo
