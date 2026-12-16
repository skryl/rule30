import Rule30.FlareLookoutCone

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

open Watched.Control.Motion.Vault.Ray (walk hop_bit)

theorem cone (x : Row) (a : Int) {m k t : Nat} (b : k+2*t<m) :
    (walk (word x a m) t).testBit k=run x t (a+k+t) := by
  induction t generalizing k with
  | zero => rw [walk,run,word_bit _ _ (by omega)];simp
  | succ t ih =>
    rw [walk,hop_bit,ih (by omega),ih (by omega),ih (by omega),run,Rule30.step]
    congr 1 <;> congr 1 <;> omega

theorem check (x : Row) (a : Int) :
    returns (word x a 23)=true ↔ run x 11 (a+11)=x (a+11) := by
  rw [returns,cone x a (by decide),word_bit _ _ (by decide),beq_iff_eq]
  have z : a+↑(0:Nat)+↑(11:Nat)=a+11 := by omega
  rw [z];rfl

def Still (x : Row) (a : Int) (k : Nat) :=
  ∀ i : Nat, i<k → run x 11 (a+11+i)=x (a+11+i)

theorem traceCheck (x : Row) (a : Int) (k : Nat) (e : Still x a k) :
    continues k (word x a 22)=true := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have q := e 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero] at q
    have t := (check x a).mpr q
    have f := ih (a+1) (by
      intro i l
      rw [show a+1+11+i=a+11+↑(i+1:Nat) by omega]
      exact e (i+1) (by omega))
    have y : word x a 23/2=word x (a+1) 22 := by
      rw [word]
      cases h : x a <;> simp [Bool.toNat] <;> omega
    rw [←y] at f
    have u := short x a 23
    have v : word x a 23%2^22=word x a 22 := crop ..
    have z : word x a 23=word x a 22 ∨ word x a 23=word x a 22+2^22 := by omega
    rw [continues,Bool.or_eq_true]
    rcases z with z|z
    · exact .inl (by rw [←z,t,f];rfl)
    exact .inr (by rw [←z,t,f];rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
