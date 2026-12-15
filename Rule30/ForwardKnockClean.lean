import Rule30.ForwardKnockPair

/-!
If a previous read ended on 11, the next target can be only
one rank deeper. Adding two front units forces a deeper target.
Shifting back by the same amount has the same physical effect.
-/
namespace Rule30.ForwardKnock
open Rotor.Front.Pair.Compass
open Queue (data budget)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk depth level scale AtLevel)
open ForwardRhythm (Active gain unit)
open ForwardBeat (raw clear see)
open ForwardLocal (now rate)

def multiple (x : Desk) : Int := if raw x 0=clear then 1 else 2
def lead (x : Desk) : Nat := if raw x 0=clear then 4 else 2

variable {p : Program} {O n d u : Nat} {x : Desk} {i : Int} {w : Word}

theorem Held.clean (h : Held p n x) (g : Active p O true n w x i)
    (m : raw x 0≠clear) : raw x (2*budget (data p).length (unit n))=clear := by
  have a := ForwardRhythm.point_level true n w
  rw [←g.date] at a
  by_cases k : 3*n+2≤depth n w
  · have j := h.open g.ready (t:=0) (by rw [Nat.add_zero];exact a) k
    rw [budget,Nat.mul_zero] at j
    exact False.elim (m j)
  have e : depth n w=3*n+1 := by
    by_cases t : (w.head?.getD false)=true <;> simp [depth,t] at k ⊢ <;> omega
  rw [e] at a
  obtain ⟨r,l⟩ := a
  obtain ⟨j,y,t⟩ := Ruler.decompose (r+1) (by omega)
  have v : AtLevel (O+x.time+2*unit n) (3*n+2+j) := by
    refine ⟨y,?_⟩
    rw [l,Nat.pow_add 2 (3*n+2) j,Nat.mul_assoc _ (2^j),←t,
      Nat.pow_add 2 (3*n) 2,Nat.pow_succ,unit]
    rw [Nat.mul_assoc _ 2 (2*r+1),Nat.mul_comm 2 (2^(3*n)),←Nat.mul_add,
      Nat.mul_assoc _ (2^2)]
    congr 1
    omega
  rw [←rate]
  exact h.open g.ready v (by omega)

theorem duration (d n : Nat) (w : Word) (b : Bool) :
    ∃ m, gain b*budget d (scale n w)=4*budget d (unit n)*m := by
  refine ⟨(if b then 17 else 16)*2^(3*w.length),?_⟩
  have a : scale n w=2^(3*w.length)*unit n := by
    rw [scale,level,Queue.limit,Nat.pow_add,Nat.mul_comm,unit]
  rw [a,rate,show gain b=4*(if b then 17 else 16) by cases b <;> rfl]
  ac_rfl

theorem Held.pick (h : Held p n x) (g : Active p O true n w x i) (b : Bool)
    (l : u+lead x*budget (data p).length (unit n)=
      now (data p).length x+gain b*budget (data p).length (scale n w))
    (z : now (data p).length x≤u) : see (data p).length x u=clear := by
  obtain ⟨m,v⟩ := duration (data p).length n w b
  rw [v,lead] at l
  rw [see]
  generalize r : budget (data p).length (unit n)=U at *
  have t := h.same g.ready (u-now (data p).length x) 1
  rw [r,Nat.mul_one] at t
  rw [←t]
  split at l
  · rename_i k
    rw [show u-now (data p).length x+4*U=0+4*U*m by omega,←r,h.same g.ready]
    exact k
  rename_i k
  rw [show u-now (data p).length x+4*U=2*U+4*U*m by omega,←r,h.same g.ready]
  exact h.clean g k

end Rule30.ForwardKnock
