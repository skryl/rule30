import Rule30.CouplerStripeSelectExchange

/-! Invert a moving-frame step from east to west. The input
row is blank from an upper bound onwards. No claim about earlier
phases is needed to undo any requested finite number of steps. -/
namespace Rule30.WriteChain.Select.Code
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared start advance add flip)

def walk (x : Row) (a : Int) : Nat → Bool × Bool
  | 0 => (false,false)
  | n+1 =>
    let p := walk x a n
    (x (a-↑(n+1:Nat)) ^^ (p.1 || p.2),p.1)

def back (x : Row) (a : Int) : Row := fun j => (walk x a (a-j).toNat).1

def rewind (x : Row) (a : Int) : Nat → Row
  | 0 => x
  | t+1 => back (rewind x a t) a

variable {x y : Row} {i a j : Int}

theorem adjacent (x : Row) (a j : Int) :
    (walk x a (a-j).toNat).2=back x a (j+1) := by
  unfold back
  by_cases h : j<a
  · rw [show (a-j).toNat=(a-(j+1)).toNat+1 by omega,walk]
  rw [show (a-j).toNat=0 by omega,show (a-(j+1)).toNat=0 by omega]
  rfl

theorem backBlank (x : Row) (a : Int) : Shared a (back x a) blanks := by
  intro j l
  rw [back,show (a-j).toNat=0 by omega]
  rfl

theorem undo (h : Shared a x blanks) : right (back x a) 1=x := by
  funext j
  by_cases l : a≤j
  · rw [(backBlank x a).after 1 j l,fixed,h _ l]
  rw [show 1=0+1 by decide,advance,Switch.Register.start]
  have e : back x a j=(x j ^^ (back x a (j+1) || back x a (j+2))) := by
    rw [show j+2=j+1+1 by omega,←adjacent x a (j+1)]
    unfold back
    rw [show (a-j).toNat=(a-(j+1)).toNat+1 by omega,walk,
      show a-↑((a-(j+1)).toNat+1:Nat)=j by omega]
  rw [e]
  simp

theorem still (h : Shared a x blanks) (t : Nat) : Shared a (rewind x a t) blanks := by
  cases t with
  | zero => exact h
  | succ t => exact backBlank _ _

theorem restore (h : Shared a x blanks) (t : Nat) : right (rewind x a t) t=x := by
  induction t with
  | zero => rw [Switch.Register.start,rewind]
  | succ t ih =>
    rw [Nat.add_comm t 1,Switch.Register.add,Nat.add_comm 1 t,rewind,undo (still h t),ih]

theorem recover (t : Nat) (h : Shared a x y) (e : Shared i (right x t) (right y t)) :
    Shared i x y := by
  intro j u
  induction d : (a-j).toNat using Nat.strongRecOn generalizing j with
  | ind d ih =>
    by_cases l : a≤j
    · exact h _ l
    have b : Shared (j+1) x y := by
      intro k v
      exact ih (a-k).toNat (by omega) (j:=k) (by omega) rfl
    have c := flip b t
    rw [e j u,Bool.xor_self] at c
    exact (show ∀a b : Bool,false=(a ^^ b) → a=b by decide) _ _ c

end Rule30.WriteChain.Select.Code
