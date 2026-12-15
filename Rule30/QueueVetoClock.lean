import Rule30.QueueVetoSwap
import Rule30.CompassQueueBoundary

/-! Every legal flag movie including its initialization has a
phase-matched copy on a productive unmarked installation. -/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)

open Ruler (frame)

def value (w : Word) := Queue.body (Siren.encode w)

theorem digit (b : Bool) (w : Word) :
    value (b::w)=2340+2*b.toNat+4096*value w := by
  rw [value,Siren.first]
  cases b <;> simp [Queue.body,Bool.toNat,value] <;> omega

def siren : Places value where
  gain i := 2*4096^i
  higher i j a := Nat.mul_lt_mul_of_pos_left
    ((Nat.pow_lt_pow_iff_right (by decide : 1<4096)).mpr a) (by decide)
  changeBit u v := by
    induction u with
    | nil =>
      rw [List.nil_append,List.nil_append,digit,digit]
      simp [Bool.toNat];omega
    | cons a u ih =>
      rw [List.cons_append,List.cons_append,digit,digit,ih,List.length_cons,Nat.pow_succ,
        Nat.mul_add]
      omega

abbrev prog := (Siren.target p).prog
def movie (r s : Nat) (b : Bool) := Siren.input p (tape r s b)

def Copy (m r s d : Nat) :=
  0<d ∧ m∣d ∧ ∀ t, frame (movie r s false) (d+t)=frame (movie r s true) t

def age (r s : Nat) (b : Bool) := (Queue.panel prog).P*(value (tape r s b)+1)

theorem counterfeit (m lo : Nat) (h : 0<m) :
    ∃ r s d, lo≤r ∧ r+s+1≤lo+m ∧ age r s false+d=age r s true ∧ Copy m r s d := by
  obtain ⟨r,s,k,l,a,g,e⟩ := align siren m lo h
  let q := Queue.panel prog
  have z : 0<q.P := q.e.positive q.i
  refine ⟨r,s,q.P*(m*k),l,a,?_,Nat.mul_pos z (Nat.mul_pos h g),
    Nat.dvd_trans (Nat.dvd_mul_right m k) (Nat.dvd_mul_left _ q.P),?_⟩
  · unfold age
    rw [e,←Nat.mul_add,show value (tape r s false)+1+m*k=value (tape r s false)+m*k+1 by omega]
  have b : value (tape r s false)≤value (tape r s true) := by omega
  have n := Queue.nested prog (Siren.encode (tape r s false)) (Siren.encode (tape r s true)) b
  unfold value at e
  rw [e,Nat.add_sub_cancel_left] at n
  intro t
  rw [Ruler.add]
  exact congrArg (fun x => frame x t) n

theorem phase {m r s d : Nat} (c : Copy m r s d) (t : Nat) : (d+t)%m=t%m := by
  obtain ⟨k,rfl⟩ := c.2.1
  exact Nat.mul_add_mod ..

theorem noFilter (m : Nat) (h : 0<m) (A : Nat → Nat → Row → Prop) :
    ¬∀ r s b, Halts next p.marked (start r s b) ↔
      ∃ t, A (tape r s b).length (t%m) (frame (movie r s b) t) := by
  intro yes
  obtain ⟨r,s,d,_,_,_,c⟩ := counterfeit m 0 h
  obtain ⟨t,e⟩ := (yes r s true).mp ⟨_,(marked r s).1⟩
  apply silent r s
  apply (yes r s false).mpr
  refine ⟨d+t,?_⟩
  rw [length,phase c,c.2.2]
  rwa [length] at e

end Rule30.QueueVeto
