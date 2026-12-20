import Rule30.GridRevisitVisitDispatchPhysical

/-!
The same socket appears during ordinary visits. The penultimate and final change of incoming pulse also preserve all 23 relevant cells. No underflow is required to enable repeated launches.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Dispatch

variable {x : Tape} {a n i r k j : Nat} {s b d : Bool}

def incoming (r : Nat) := ((Saturate.head r).take 10).reverse

def response (r : Nat) (s b d : Bool) :=
  Repeat.manyBits (incoming r)
    (Repeat.manyBits (stack (epoch s b d%64)) (page (index (epoch s b d/64))))

def positive (s b d : Bool) : Nat :=
  (if s then 0x6d4fb001 else 0x6d4f8f9d) ||| (top s b d <<< 31)

theorem active (r : Nat) (s b d : Bool) :
    response (r+1) s b d % 2^36=positive s b d := by
  have p : incoming (r+1)=incoming 1 ∨ incoming (r+1)=incoming 2 := by
    cases r with
    | zero => exact Or.inl rfl
    | succ r =>
      right
      simp only [incoming,Saturate.head,Nat.succ_ne_zero,if_false,Nat.succ.injEq]
  unfold response
  rcases p with p|p <;> rw [p] <;> cases s <;> cases b <;> cases d <;> decide +kernel

theorem present (r : Nat) (s b d : Bool) (j : Nat) (l : 13≤j) (u : j<36) :
    (response r s b d).testBit j=(code36 s b d).testBit j := by
  have a : ∀s b d : Bool,∀j : Fin 23,
      (positive s b d).testBit (13+j.val)=(code36 s b d).testBit (13+j.val) := by
    decide +kernel
  rw [←show (response r s b d%2^36).testBit j=(response r s b d).testBit j by
      rw [Nat.testBit_mod_two_pow,decide_eq_true u];rfl]
  cases r with
  | zero => exact congrArg (fun w : Nat => w.testBit j) (arrived s b d)
  | succ r =>
    rw [active]
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le l
    exact a s b d ⟨z,by omega⟩

theorem record (h : Both x n r 3 true a) :
    drop (steps x 10) n=fillTrace (incoming r) (side 3 true a) := by
  have w := Live.split (x:=x) (n:=n) (u:=incoming r) (a:=(Saturate.head r).drop 10)
    (by rw [incoming,List.reverse_reverse,List.take_append_drop];exact h.1.lead)
  have z := w.1
  rw [At,show (incoming r).length=10 by match r with | 0 | 1 | _+2 => rfl] at z
  rw [Repeat.before,z,h.2]

theorem phaseR (h : Both x n r 3 true a) (g : a%32768=epoch s b d)
    (j : Nat) (l : 13≤j) (u : j<36) :
    steps x 10 (n+j)=(code36 s b d).testBit j := by
  change drop (steps x 10) n j=_
  have w := grid (a/64)
  rw [show index (a/64)=index (epoch s b d/64) by
    apply Fin.ext;unfold index;simp only;omega] at w
  have v := fillLocalMany w (stack (epoch s b d%64))
  rw [add,show 64*(a/64)+epoch s b d%64=a by omega,Repeat.many_ok] at v
  rw [record h,fillLocalMany v _ _ u,Repeat.many_ok]
  exact present r s b d j l u

theorem again (h : Both x n r 3 true (sum s k)) :
    Pins (steps x 10) n s (odd k) (odd (k/2)) s := by
  obtain ⟨v,p,y⟩ := emitted s (odd k) (odd (k/2))
  have e := phaseR h (epoch_eq s k)
  refine ⟨(e 13 (by decide) (by decide)).trans v,?_,?_⟩
  · intro j l
    rw [Nat.add_assoc,e _ (by omega) (by omega)]
    exact p ⟨j,l⟩
  · intro j l
    rw [Nat.add_assoc,e _ (by omega) (by omega)]
    exact y ⟨j,l⟩

theorem ordinary (h : a+17+j=sum s k) (l : j≤i) :
    Pins (steps (input i a 3 true) (time j+10)) (port i) s (odd k) (odd (k/2)) s := by
  have t := pair i a 3 true l
  rw [h] at t
  rw [steps_add]
  exact again t

end Dispatch

end Rule30.Grid.Revisit.Visit
