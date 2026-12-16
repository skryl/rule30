import Rule30.PentaTwinDate

/-! A multiple of five initial zero commands delays the entire raw
execution without changing a single later phase. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line tick table)
open ForwardLoom.Bobbin.Fifo (phase)

def delay (k : Nat) (w : List Bool) := List.replicate k false ++ w

theorem delay_left (P : Tape) (w : List Bool) {k t : Nat} (e : t≤k) :
    line (Binary.source P) (delay k w) t = delay (k-t) w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tick,ih (by omega),show k-t = (k-(t+1))+1 by omega,delay,List.replicate_succ]
    rfl

theorem delay_zero (P : Tape) (w : List Bool) {k t : Nat} (e : t<k) :
    (line (Binary.source P) (delay k w) t).head? = some false := by
  rw [delay_left P w (Nat.le_of_lt e),delay,show k-t = k-(t+1)+1 by omega,List.replicate_succ]
  rfl

theorem delay_right (P : Tape) (w : List Bool) {k : Nat} (e : k%5=0) (t : Nat) :
    line (Binary.source P) (delay k w) (k+t) = line (Binary.source P) w t := by
  induction t with
  | zero =>
    rw [Nat.add_zero,delay_left P w (Nat.le_refl _),Nat.sub_self]
    rfl
  | succ t ih =>
    have a : table (Binary.source P) (k+t) = table (Binary.source P) t := by
      change Binary.birth P (phase (k+t)) = Binary.birth P (phase t)
      apply congrArg (Binary.birth P)
      apply Fin.ext
      change (k+t)%5=t%5
      rw [Nat.add_mod,e,Nat.zero_add,Nat.mod_mod]
    rw [←Nat.add_assoc,tick,tick,ih,a]

end Rule30.Penta.Twin
