import Rule30.CouplerClock

/-! A complete Canal half-line at a later time forces a shorter
one at every earlier time. In the inverse rule 26 consecutive
cells, in any of the 13 phases, forget both unknown eastern bits. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Pair push)

def recover (p : Nat) (a : Pair) : Nat → Pair
  | 0 => a
  | i+1 => push (ground p i) (recover p a i)

def adjacent (x : Row) (d : Int) (i : Nat) := (x (d-↑i),x (d-↑i+1))

theorem forget (p : Nat) (a : Pair) : recover (p+1) a 26=field p 26 := by
  have c : ∀ q : Fin 13, ∀ b e : Bool,
      recover (q.val+1) (b,e) 26=field q.val 26 := by decide +kernel
  have m (i : Nat) : recover (p+1) a i=recover (p%13+1) a i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [recover,ih,recover,ground,ground,field,field,
        show (p+1)%13=(p%13+1)%13 by omega]
  rw [m,c ⟨p%13,by omega⟩ a.1 a.2]
  simp [field]

theorem forgotten (p : Nat) (a : Pair) (n : Nat) :
    recover (p+1) a (26+n)=field p (26+n) := by
  induction n with
  | zero => exact forget p a
  | succ n ih => rw [←Nat.add_assoc,recover,ih,back]

variable {x : Row} {d : Int} {p : Nat}

theorem unstep (h : Lower (step x) d p) (i : Nat) :
    adjacent x d i=recover p (adjacent x d 0) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [recover,←ih,←h]
    unfold adjacent push
    rw [step,show d-↑(i+1:Nat)=d-↑i-1 by omega,
      show d-↑i-1+1=d-↑i by omega]
    exact Prod.ext ((show ∀ a b c : Bool,
      localRule (localRule a b c) b c=a by decide) _ _ _).symm rfl

theorem retreat (h : Lower (step x) d p) : Lower x (d-41) p := by
  have v : Lower (step x) d (p+12+1) := h.phase (by omega)
  have z : Lower x (d-41) (p+12+1) := by
    intro i
    have a := unstep v (26+(15+i))
    rw [forgotten] at a
    rw [show d-41-↑i=d-↑(26+(15+i):Nat) by omega]
    have b := congrArg Prod.fst a
    rw [show 26+(15+i)=i+41 by omega,skew] at b
    rw [show 26+(15+i)=i+41 by omega]
    exact b
  exact z.phase (by omega)

end Rule30.Copper
