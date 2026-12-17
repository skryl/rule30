import Rule30.CounterBranchControl
import Rule30.CounterSpreadCompare

/-!
Independent choices of observation phase cannot conceal the effect
on higher writes. Once ready, even two runs started at unrelated
times have an equal-old, different-new update every half-period.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake

variable {x y : Row} {i j k : Int} {p n : Nat} {c d : Bool}

structure Write (x y : Row) (j k : Int) (n : Nat) : Prop where
  old : ray x n j=ray y n k
  zero : ray x n (j-1)=false ∧ ray y n (k-1)=false
  signal : ray x n (j-2)≠ray y n (k-2)
  fresh : ray x (n+1) j≠ray y (n+1) k

theorem write (a : Rail x p j) (b : Rail y p k) (l : ray x n j=ray y n k)
    (r : ray x (n+1) j≠ray y (n+1) k) : Write x y j k n := by
  refine ⟨l,⟨a.guard _,b.guard _⟩,?_,r⟩
  intro e
  apply r
  rw [Carrier.advance,Carrier.advance,a.guard,b.guard,e,l]

theorem fresh (a : Rail x p j) (b : Rail y p k) (u : 0<p)
    (e : ¬SameDrive x y j k) : ∃ n : Nat, n<p ∧ Write x y j k n := by
  let f (t : Nat) := ray x t j ^^ ray y t k
  apply Classical.byContradiction
  intro miss
  have g (t : Nat) : f t=f 0 := by
    have eq (n : Nat) : f (0+n+p)=f (0+n) := by
      unfold f
      rw [a.flip,b.flip]
      simp
    rw [← Nat.zero_add t]
    apply CounterSpread.circle u eq
    intro w l r z
    apply miss
    obtain ⟨s,t⟩ := (show ∀ a b c d : Bool, (a ^^ b)=false ∧ (c ^^ d)=true →
      a=b ∧ c≠d by decide) _ _ _ _ z
    exact ⟨w,by omega,write a b s t⟩
  apply e
  intro t
  have q := (g (t+1)).trans (g t).symm
  unfold f at q
  rw [Carrier.advance,Carrier.advance,a.guard,b.guard] at q
  exact (show ∀ a b c d : Bool,
    (localRule a false b ^^ localRule c false d)=(b ^^ d) → a=c by decide) _ _ _ _ q

theorem Routing.writes (h : Routing x c) (g : Routing y d) (r : c≠d)
    (a : Rail x p j) (b : Rail y p k) (l : (addr c:Int)<j) (pos : 0<p) :
    ∃ w : Nat, w<p ∧ Write x y j k w ∧ Write x y j k (w+p) ∧
      ray x (w+p) j=(!ray x w j) := by
  obtain ⟨w,l,q⟩ := fresh a b pos (h.different g r a b l)
  refine ⟨w,l,q,write a b ?_ ?_,a.flip w⟩
  · rw [a.flip,b.flip,q.old]
  rw [show w+p+1=w+1+p by omega,a.flip,b.flip]
  simpa using q.fresh

def delay (n : Nat) := 12*2^n

theorem Routing.above (h : Routing x c) (a : Slot x (delay n) j) : (addr c:Int)<j := by
  obtain ⟨k,l,b⟩ := h.chosen.unbounded (by decide) (n+1)
  rw [show 6*2^(n+1)=delay n by rw [Nat.pow_succ',←Nat.mul_assoc]; rfl] at b
  have := b.unique a
  omega

theorem Slot.ready (a : Slot x p j) : ∃ s, ∀ t≥s, Rail (ray x t) p j := by
  obtain ⟨s,h⟩ := a
  refine ⟨s,fun t l => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Carrier.add]
  exact h.later k

theorem Routing.forever (h : Routing x c) (g : Routing y d) (r : c≠d)
    (a : Slot x (delay n) j) (b : Slot y (delay n) k) :
    ∃ u v : Nat, ∀ s≥u, ∀ t≥v, ∃ w : Nat, w<delay n ∧
      Write (ray x s) (ray y t) j k w ∧
      Write (ray x s) (ray y t) j k (w+delay n) ∧
      ray (ray x s) (w+delay n) j=(!ray (ray x s) w j) := by
  obtain ⟨u,e⟩ := a.ready
  obtain ⟨v,f⟩ := b.ready
  exact ⟨u,v,fun s l t m => (h.after s).writes (g.after t) r (e _ l) (f _ m) (h.above a)
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _))⟩

end Rule30.CounterBranch
