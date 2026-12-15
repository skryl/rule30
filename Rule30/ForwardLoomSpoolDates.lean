import Rule30.ForwardLoomSpoolCrossing

/-! At fixed raw length, increasing the prehistory depth strictly
decreases the remaining command count, contact tick, and first
missing beat, even when both operands and prefix words also vary. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch limit body formula)

private theorem floor (w : Word) : 2^(3*w.length)≤2*body w+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [body,List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl]
    omega

theorem order {w v : Word} {i j : Nat} (e : w.length=v.length) (l : i<j) :
    launch i w<launch j v := by
  apply Nat.lt_of_le_of_lt (Rotor.Front.Pair.Compass.Queue.range _ _).2
  rw [limit,e,Nat.pow_add,formula]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right (body v+1) (Nat.pow_le_pow_right
    (by decide : 0<2) l))
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by have := floor v;omega) (Nat.two_pow_pos _)

variable {n b c z b' c' z' : Nat} {s s' : Word}

theorem ordered (h : Valid n b z s) (l : c≤n) (a : b≤c)
    (h' : Valid n b' z' s') (l' : c'≤n) (a' : b'≤c') (e : z<z') :
    let w := input n b c z s
    let v := input n b' c' z' s'
    index n z'<index n z ∧ ticks n v<ticks n w ∧ report n v<report n w ∧ pin n v<pin n w := by
  let w := input n b c z s
  let v := input n b' c' z' s'
  have p := h.past l
  have q := h'.past l'
  have u : start n w<start n v := by
    unfold w v
    rw [start,start,launchDate h l a,launchDate h' l' a']
    apply Nat.mul_lt_mul_of_pos_left _ (Fold.positive n)
    apply order ((h.lengthIn l).trans (h'.lengthIn l').symm)
    rw [address,address,steps,steps,h.density l,h'.density l'];omega
  have := p.total;have := q.total;have := p.geometry;have := q.geometry
  dsimp only
  unfold w v at u
  exact ⟨earlierEnd h'.low e,by omega,by omega,by omega⟩

end Rule30.ForwardLoom.Spool
