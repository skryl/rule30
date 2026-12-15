import Rule30.TransitStrideSet
import Rule30.CompassQueueFilterMark

/-!
On both installed layouts there is a marked and an unmarked
preparation agreeing to every prescribed finite dyadic precision.
The Ring argument keeps the full 13-colour exterior in phase.
-/
namespace Rule30.Transit.Stride
open Rotor.Front.Pair.Compass
open Pulse (Word)

def zeros (n : Nat) : Word := List.replicate (n+1) false

theorem zeros_eq (n : Nat) : zeros n=false::List.replicate n false :=
  List.replicate_succ

namespace Binary

theorem common (p : CTS.Program) (n : Nat) (v : Word) :
    Common 2 n (Queue.stamp p (zeros n++v)) (Queue.stamp p (zeros n)) := by
  let w := zeros n
  let P := (Queue.panel p).P
  have a : 2*2^n ∣ 2^(3*w.length) := by
    rw [Nat.mul_comm,←Nat.pow_succ]
    apply Nat.pow_dvd_pow
    simp [w,zeros];omega
  obtain ⟨d,g⟩ := a
  have e : Queue.stamp p (w++v)=Queue.stamp p w+
      2*2^n*(P*d*Queue.body v) := by
    simp only [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,Queue.append,g]
    rw [Nat.add_right_comm (Queue.body w),Nat.mul_add,Nat.add_right_comm _ _ 1]
    unfold P
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  exact ⟨Queue.stamp p w,_,0,e,by simp [w]⟩

end Binary

namespace Hex
open Ring (body digit launch)

def age (v : Word) := 32*launch 0 v+1

theorem aligned (n : Nat) :
    ∃ c : Nat, ∀ v : Word, ∃ d : Nat, body (zeros n++v)=c+16^n*13*d := by
  induction n with
  | zero =>
    refine ⟨7,?_⟩
    intro v
    have h : body (zeros 0++v)%13=7 := Ring.reduced _
    refine ⟨body (zeros 0++v)/13,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,←h,Nat.mod_add_div]
  | succ n ih =>
    obtain ⟨c,a⟩ := ih
    refine ⟨12+16*c,?_⟩
    intro v
    obtain ⟨d,l⟩ := a v
    have u : zeros (n+1)=false::zeros n := List.replicate_succ
    have b : digit false (zeros n++v).head?=12 := by rw [zeros_eq];rfl
    refine ⟨d,?_⟩
    rw [u,List.cons_append,body,b,l,Nat.mul_add,Nat.pow_succ',Nat.add_assoc]
    simp only [Nat.mul_assoc]

theorem common (n : Nat) (v : Word) : Common 26 n (age (zeros n++v)) (age (zeros n)) := by
  obtain ⟨c,g⟩ := aligned n
  have h : 2^n ∣ 16^n := by
    rw [show 16=2^4 by decide,←Nat.pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)
  obtain ⟨a,e⟩ := h
  have z (w : Word) : ∃ f, age (zeros n++w)=32*(c+1)+1+26*2^n*f := by
    obtain ⟨d,l⟩ := g w
    refine ⟨16*a*d,?_⟩
    simp only [age,launch,Ring.scale,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,l,e]
    rw [Nat.add_right_comm c,Nat.mul_add,Nat.add_right_comm _ _ 1]
    congr 1
    rw [show 32=2*16 by decide,show 26=2*13 by decide]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  obtain ⟨f,h⟩ := z v
  obtain ⟨r,k⟩ := z []
  rw [List.append_nil] at k
  exact ⟨_,f,r,h,k⟩

end Hex
end Rule30.Transit.Stride
