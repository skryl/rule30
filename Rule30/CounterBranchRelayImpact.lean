import Rule30.CounterBranchRelayOutcomes

/-! The spacing of the two selected addresses is carried by every higher digit. Different spacings force different writes on equal old bits, even with independently chosen late phases. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

structure Pair (x : Row) (i j : Int) : Prop where
  low : Slot x 6 i
  high : Slot x 12 j

variable {x y : Row} {i j a b k l : Int} {p : Nat}

theorem geometry (q r s : Bool) :
    Pair (input q r s) (lower (q && r)) (upper (q && r) s) :=
  let h := (result q r).1 s
  ⟨⟨time,h.near.rail⟩,⟨time,h.far⟩⟩

theorem Pair.different (h : Pair x i j) (g : Pair y a b) (d : j-i≠b-a)
    (u : Rail x p k) (v : Rail y p l) (r : j<k) : ¬SameDrive x y k l := by
  intro e
  have f := h.low.lt h.high
  have z := e.offset u v h.low g.low (by omega)
  have w := e.offset u v h.high g.high r
  omega

theorem Pair.after (h : Pair x i j) (s : Nat) : Pair (ray x s) i j :=
  ⟨h.low.later s,h.high.later s⟩

def Response (x y : Row) (k l : Int) (p : Nat) :=
  Slot x p k ∧ Slot y p l ∧
    ∃m n : Nat,∀s≥m,∀t≥n,∃u : Nat,u<p ∧
      Write (ray x s) (ray y t) k l u ∧
      Write (ray x s) (ray y t) k l (u+p) ∧
      ray (ray x s) (u+p) k=(!ray (ray x s) u k)

theorem Pair.distinct (h : Pair x i j) (g : Pair y a b) (d : j-i≠b-a)
    (n : Nat) :
    ∃k l : Int,j+n<k ∧ b+n<l ∧ Response x y k l (12*2^(n+1)) := by
  obtain ⟨k,e,r⟩ := h.high.unbounded (by decide) (n+1)
  obtain ⟨l,f,z⟩ := g.high.unbounded (by decide) (n+1)
  obtain ⟨m,u⟩ := r.ready
  obtain ⟨o,v⟩ := z.ready
  refine ⟨k,l,by omega,by omega,r,z,m,o,?_⟩
  intro s hs t ht
  have A := u s hs
  have B := v t ht
  have bad := (h.after s).different (g.after t) d A B (by omega)
  obtain ⟨w,c,q⟩ := fresh A B (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) bad
  refine ⟨w,c,q,write A B ?_ ?_,A.flip w⟩
  · rw [A.flip,B.flip,q.old]
  have jmp (p : Nat) : w+p+1=w+1+p := by omega
  rw [jmp,A.flip,B.flip]
  simpa using q.fresh

theorem branches (q r s a b c : Bool)
    (d : upper (q && r) s≠upper (a && b) c) (n : Nat) :
    ∃k l : Int,↑(upper (q && r) s)+n<k ∧ ↑(upper (a && b) c)+n<l ∧
      Response (input q r s) (input a b c) k l (12*2^(n+1)) := by
  apply (geometry q r s).distinct (geometry a b c) _ n
  have z : ∀i j s c : Bool, upper i s≠upper j c →
      (↑(upper i s):Int)-↑(lower i)≠↑(upper j c)-↑(lower j) := by decide
  exact z _ _ _ _ d

end Rule30.CounterBranch.Relay
