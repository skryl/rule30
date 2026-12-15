import Rule30.ForwardLoomCapsuleSound
import Rule30.ForwardLoomCapsuleContact

/-! All four assignments to the two raw table sites on tick one
and the literal output on the six contact sites. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Beacon (Stable)
set_option exponentiation.threshold 16000
set_option maxRecDepth 16000

variable (n : Nat)

theorem rawVeto :
    let x := run (board n true) 1
    Stable (trial n 1 (flip x (firstRule n))) ∧
    Stable (trial n 1 (flip x (nextRule n))) ∧
    Stable (trial n 1 (flip (flip x (firstRule n)) (nextRule n))) := by
  dsimp only
  rw [step,firstRule,nextRule,
    show base n+36=origin n+1+↑(6263:Nat) by unfold base;omega,
    show base n+37=origin n+1+↑(6264:Nat) by unfold base;omega,
    Canal.complement,Canal.complement,Canal.complement]
  have h : ∃ j : Nat,origin n=41*↑j ∧ (1+j)%13=1%13 :=
    ⟨13*n,by unfold origin;omega,by omega⟩
  exact ⟨continuation n (by decide) h (suppressA n),
    continuation n (by decide) h (suppressB n),continuation n (by decide) h (suppressC n)⟩

def alter (a b : Bool) :=
  if a then (if b then once else B) else (if b then A else C)

def written (n : Nat) (a b : Bool) := Canal.lay (origin n) 1 (alter a b)

theorem installed (a b : Bool) :
    written n a b (firstRule n)=a ∧ written n a b (nextRule n)=b := by
  rw [written,firstRule,nextRule,
    show base n+36=origin n+1+↑(6263:Nat) by unfold base;omega,
    show base n+37=origin n+1+↑(6264:Nat) by unfold base;omega,Canal.upper,Canal.upper]
  cases a <;> cases b <;> decide +kernel

theorem assignment (a b : Bool) :
    written n a b=(if b then id else fun x => flip x (nextRule n))
      (if a then run (board n true) 1 else flip (run (board n true) 1) (firstRule n)) := by
  rw [step,firstRule,nextRule,
    show base n+36=origin n+1+↑(6263:Nat) by unfold base;omega,
    show base n+37=origin n+1+↑(6264:Nat) by unfold base;omega,Canal.complement]
  cases a <;> cases b <;> simp only [if_neg (by decide : ¬false=true),if_pos rfl,id_eq,ite_true]
  all_goals first | rw [Canal.complement];rfl | rfl

theorem slice (a b : Bool) :
    ∀ i : Fin 6,run (written n a b) 865 (face n+↑i.val)=
      ((if a ∧ b then 63 else 20) : Nat).testBit i.val := by
  have h : Rotor.Front.Pair.Compass.Queue.Fast.Top (written n a b) (base n+1)
      (if a then (if b then 0x1d0a8c148b else 0x1d0a8c148b ^^^ 2^36)
       else (if b then 0x1d0a8c148b ^^^ 2^35 else 0x1d0a8c148b ^^^ 2^35 ^^^ 2^36)) := by
    intro i
    rw [written,show base n+1+↑i=origin n+1+↑(6228+i:Nat) by unfold base;omega,
      Canal.upper,←Nat.testBit_shiftRight]
    congr 1
    cases a <;> cases b <;> decide +kernel
  intro i
  rw [show face n+↑i.val=base n+1+↑(20+i.val:Nat)+↑(865:Nat) by unfold face base pin;omega]
  exact (h.run 865 (20+i.val)).trans ((show ∀a b : Bool,∀i : Fin 6,
    (Watched.Control.Motion.Vault.Ray.walk
      (if a then (if b then 0x1d0a8c148b else 0x1d0a8c148b ^^^ 2^36)
       else (if b then 0x1d0a8c148b ^^^ 2^35 else 0x1d0a8c148b ^^^ 2^35 ^^^ 2^36)) 865).testBit (20+i.val)=
      ((if a ∧ b then 63 else 20) : Nat).testBit i.val by decide +kernel) a b i)

end Rule30.ForwardLoom.Capsule
