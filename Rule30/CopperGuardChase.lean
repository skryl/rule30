import Rule30.CopperGuardPace

/-!
A chase at speed three, then one final period at speed zero,
one or two, restores the survivor phase. The resulting launch
is ahead of every other cursor, so all can rejoin by moving
forward only.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open CTS (Program)
open Queue (launch limit)
open Queue.Echo (Trace Launch)

def Chase (L : Trace) (B s r t : Nat) :=
  ∃ e z a u v, Drain L s r e z ∧
    Cycles L e 3 s z (B/3) a u ∧
    Cycles L e (B%3) a u 1 t v ∧ v≤t

variable {L : Trace} {s r t z b e n u j B : Nat} {p : Program} {w : Word}

theorem Cycles.forward (h : Cycles L e b s r n t z) : s≤t ∧ r≤z := by
  induction n generalizing t z with
  | zero => rw [Cycles] at h;omega
  | succ n ih =>
    obtain ⟨x,v,f,_,d⟩ := h
    have := ih f
    have := d.exact
    omega

theorem Chase.forward (h : Chase L B s r t) (g : s≤r) : r≤t := by
  obtain ⟨_,_,_,_,_,f,m,n,b⟩ := h
  exact Nat.le_trans (f.forward g).2.2
    (Nat.le_trans m.forward.2 (Nat.le_trans n.forward.2 b))

theorem Chase.unique (h : Chase L B s r t) (g : Chase L B s r z) : t=z := by
  obtain ⟨_,_,_,_,_,f,m,n,_⟩ := h
  obtain ⟨_,_,_,_,_,f',m',n',_⟩ := g
  obtain ⟨rfl,rfl⟩ := f.unique f'
  obtain ⟨rfl,rfl⟩ := m.unique m'
  exact (n.unique n').1

theorem chase (h : Launch p L s j (encode w)) (g : Near s r j) (b : 2444≤B) :
    Chase L B s r (s+B*2^(limit j (encode w))) := by
  let k := limit j (encode w)
  obtain ⟨e,d,f,c⟩ := drain h g
  have i := cycles f 1627 s 3 (B/3)
  have m := cycles f (1627+B/3) (s+3*(B/3)*2^k) (B%3) 1
  rw [Nat.mul_one,Nat.add_assoc s,←Nat.add_mul,show 3*(B/3)+B%3=B by omega] at m
  refine ⟨_,_,_,_,_,d,i,m,?_⟩
  have a : e≤s+2^k := by unfold k;omega
  have l := Nat.mul_le_mul_right (2^k) (show 1627+B/3+1+1≤B by omega)
  rw [Nat.succ_mul] at l
  change e+(1627+B/3+1)*2^k≤s+B*2^k
  omega

theorem installed (h : Launch p L s j (encode w)) (g : Near s r j)
    (v : Word) (b : 2444≤Queue.body v) :
    ∃ t, Chase L (Queue.body v) s r t ∧ Launch p L t j (encode w++v) := by
  refine ⟨_,chase h g b,h.move ?_⟩
  rw [Queue.added,Nat.mul_comm (Queue.body v),Nat.add_comm]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
