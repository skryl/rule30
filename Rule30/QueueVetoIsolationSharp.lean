import Rule30.QueueVetoIsolation

/-! The quiet lengths 19, 3 and 6 and the 14-site width cannot be
decreased individually. Each witness uses two ordinary Rule 30 rows. -/
namespace Rule30.QueueVeto.Gate
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink Ancestry
variable {x : Row} {b : Int} {p t z : Nat}
namespace Dual

variable {y : Row} {d : Int} {a s : Nat}

def Trial (b : Int) (n t s p a z w : Nat) :=
  let x := lay b p z
  let y := lay b a w
  Lower x b p ∧ Lower y b a ∧ (p+t)%13=3 ∧ (a+s)%13=3 ∧
  First x b (t+8) ∧ Quiet y b s ∧ Same (run x t) (run y s) b b n ∧
  run x t (b+5)=true ∧ run y s (b+5)=false

private def seen (n v : Nat) (p y : Nat) := p%13==3 && agree n y v

private theorem readAt {n v : Nat} (b : Int) (e : inspect (seen n v) t p z=true) :
    Quiet (lay b p z) b t ∧ (p+t)%13=3 ∧ Has (run (lay b p z) t) (b+1) n v := by
  obtain ⟨u,r,h,k⟩ := inspected e b
  rw [seen,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨fun j l => (u.1 j l).2,h.1,?_⟩
  rw [k]
  have m : Has (lay b (p+t) r) (b+1) n r := fun _ _ => (upper ..).symm
  exact m.replace (Nat.le_refl _) h.2

private theorem fires (b : Int) (d : clock (p+t)=false) (e : inspect on t p z=true) : First (lay b p z) b t := by
  obtain ⟨u,_,h,k⟩ := inspected e b
  refine ⟨⟨u.2.current.trans d,?_⟩,fun j l => (u.1 j l).2⟩
  rw [k,top]
  exact h

private theorem witness {w n : Nat} (b : Int) (v : Nat) (k : 4<n)
    (h : v.testBit 4=true) (high : inspect (seen n v) t p z=true)
    (low : inspect (seen n (v ^^^ 16)) s a w=true)
    (contact : inspect on (t+8) p z=true) : Trial b n t s p a z w := by
  obtain ⟨_,e,u⟩ := readAt b high
  obtain ⟨q,f,r⟩ := readAt b low
  have d : clock (p+(t+8))=false := by
    rw [clock,show (p+(t+8))%13=11 by omega]
    decide
  refine ⟨lower _ _ _,lower _ _ _,e,f,fires b d contact,q,?_,?_,?_⟩
  · intro i l g
    rw [←r i l,←u i l,Nat.testBit_xor,show 16=(2:Nat)^4 by decide,Nat.testBit_two_pow]
    simp [g,Ne.symm g]
  · rw [show b+5=b+1+↑(4:Nat) by omega,←u 4 k,h]
  rw [show b+5=b+1+↑(4:Nat) by omega,←r 4 k,Nat.testBit_xor,h]
  decide

theorem shorterStrip (b : Int) :
    Trial b 13 19 19 10 10 0x17526e4 0x1201b084 ∧ Off (lay b 10 0x1201b084) b := by
  constructor
  · exact witness b 0x1bf6 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.silent (k:=42) (by decide +kernel) b

theorem shorterWait (b : Int) :
    Trial b 14 18 18 11 11 0x60de 0x64ccc92 ∧ First (lay b 11 0x64ccc92) b 39 := by
  constructor
  · exact witness b 0x3f6 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact fires b (by decide) (by decide +kernel)

theorem shorterControl (b : Int) :
    Trial b 14 19 2 10 1 0x70b9fcc 0x1a ∧ Off (lay b 1 0x1a) b := by
  constructor
  · exact witness b 0x7a (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.silent (k:=3) (by decide +kernel) b

theorem shorterAgreement (b : Int) :
    Trial b 14 19 5 10 11 0x817b84 0xb4b2 ∧ First (lay b 11 0xb4b2) b 13 := by
  constructor
  · exact witness b 0x205e (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact fires b (by decide) (by decide +kernel)

end Dual
end Rule30.QueueVeto.Gate
