import Rule30.PentaTollSwiftWakeAdderPhase

/-!
Two fixed stored digits supply all four input pairs. A separator
at 113 is always zero, its eastern neighbor at 115 always one.
The upper digit at 114 therefore retains a changed phase and emits
its complement on 116. The next column performs a NOR.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
open Carrier
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def originTime (n : Nat) := 620+20*n

theorem walls (b c : Bool) {t : Nat} (l : 610≤t) :
    ray (input b c) t 113=false ∧ ray (input b c) t 115=true := by
  have table : ∀ b c : Bool,∀ i : Fin 20,
      atRay b c (610+i.val) 113=false ∧ atRay b c (610+i.val) 115=true := by decide +kernel
  rw [settled b c l (by decide) (by decide),settled b c l (by decide) (by decide)]
  exact table b c ⟨(t-610)%20,by omega⟩

def trace (x : Nat → Row) (t : Nat) :=
  (x (t-10) 91,x (t-10) 114,x (t-1) 114,x t 91,x t 112,x t 114,
    x (t+1) 112,x (t+2) 112,x (t+3) 112)

theorem digits (b c : Bool) (n : Nat) :
    trace (ray (input b c)) (originTime n)=(b,c,c,b,b,!c,false,!b,!b) := by
  have table : ∀ b c : Bool,trace (atRay b c) 620=(b,c,c,b,b,!c,false,!b,!b) := by
    intro p q; cases p <;> cases q <;> decide +kernel
  have f (t : Nat) (j : Int) (l : 610≤t) (p : t≤623) (v : 0≤j) (e : j≤117) :
      ray (input b c) (t+20*n) j=atRay b c t j := by
    rw [again _ _ l n j e,accurate _ _ _ _ (by omega) (by omega)]
  rw [trace,originTime,show 620+20*n-10=610+20*n by omega,
    show 620+20*n-1=619+20*n by omega,show 620+20*n+1=621+20*n by omega,
    show 620+20*n+2=622+20*n by omega,show 620+20*n+3=623+20*n by omega]
  repeat rw [f _ _ (by decide) (by decide) (by decide) (by decide)]
  exact table b c

theorem opposite (b c : Bool) {t : Nat} (l : 610≤t) :
    ray (input b c) (t+10) 114=(!ray (input b c) t 114) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction d with
  | zero =>
    rw [settled b c (by decide) (by decide) (by decide),
      settled b c (by decide) (by decide) (by decide)]
    cases b <;> cases c <;> decide +kernel
  | succ d ih =>
    rw [←Nat.add_assoc,show 610+d+1+10=610+d+10+1 by omega,advance _ (610+d+10) 114,advance _ (610+d) 114,
      show (114:Int)-2=112 by decide,show (114:Int)-1=113 by decide,
      (periodic _ _ (by omega)).2 112 (by decide),(walls b c (by omega)).1,
      (walls b c (by omega)).1,ih]
    exact (show ∀ a b : Bool,localRule a false (!b)=(!localRule a false b) by decide) _ _

theorem positions (b c : Bool) (n : Nat) :
    let x := ray (input b c)
    let t := originTime n
    x (t-10) 91=b ∧ x (t-10) 114=c ∧ x (t-1) 114=c ∧ x t 91=b ∧
    x t 112=b ∧ x t 114=(!c) ∧ x (t+1) 112=false ∧
    x (t+2) 112=(!b) ∧ x (t+3) 112=(!b) := by
  simpa only [trace,Prod.mk.injEq] using digits b c n

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
