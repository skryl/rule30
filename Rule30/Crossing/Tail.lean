import Rule30.Crossing.Infinite

/-!
The infinite chain uses fixed periodic tails. The proof uses only a
finite window and left permutivity. This works generally when the
left half of a later row is a translate of an earlier half-row.
-/
namespace Rule30.PhaseReader
open Routing Plan.Packed

namespace Tail

/-- A right-moving coordinate i on the first row coincides with i-d
on the second row. The displacement d must be positive. -/
def Return (x : Row) (t u d : Nat) :=
  ∀ i : Int, i < 0 → front x u (i-d) = front x t i

def size (t u d : Nat) := max (2*u) (d+2*t)

variable {x : Row} {t u d : Nat}

private theorem extend (h : Return x t u d) (pos : 0 < d)
    {i j : Int} (hi : i+d < 0) (hj : j+d < 0)
    (eq : ∀ a : Int, 0 < a → a ≤ size t u d → x (i+a) = x (j+a)) :
    x i = x j := by
  have wide : 2*u ≤ size t u d := Nat.le_max_left ..
  have early : d+2*t ≤ size t u d := Nat.le_max_right ..
  let y := atSite x i
  let z := atSite x j
  have first : front y t d = front z t d := by
    apply light_cone
    intro a lo upper
    exact eq a (by omega) (by omega)
  have late : front y u 0 = front z u 0 := by
    have copy (k : Int) (neg : k+d < 0) :
        front (atSite x k) u 0 = front (atSite x k) t d := by
      rw [Memory.Route.Connect.local_eq,Memory.Route.Connect.local_eq,atSite,atSite,Int.add_zero,
        ← h _ neg,show k+d-(d:Int)=k by omega]
    exact (copy i hi).trans (first.trans (copy j hj).symm)
  let rest : Row := fun a => if a ≤ size t u d then z a else y a
  have agree : ∀ a, (0+(u:Int))-u < a → y a = rest a := by
    intro a lo
    rw [show rest a = (if a ≤ size t u d then z a else y a) from rfl]
    split
    · exact eq a (by omega) (by omega)
    · rfl
  have aux : front y u 0 = front rest u 0 := by
    rw [late]
    apply light_cone
    intro a _ upper
    exact (if_pos (by omega : a ≤ size t u d)).symm
  have corner := Op.edge y rest u (0+u) agree
  unfold front at aux
  rw [aux,show (0+(u:Int))-u=0 by omega] at corner
  have e : rest 0 = z 0 := if_pos (by omega)
  rw [e,Bool.xor_self] at corner
  have out : y 0 = z 0 := by
    generalize y 0 = a at corner ⊢
    generalize z 0 = b at corner ⊢
    cases a <;> cases b <;> trivial
  simpa [y,z,atSite] using out

/-- Matching windows imply matching cells arbitrarily far to the left.
The bound gives a terminating algorithm to find a period. -/
theorem periodic (h : Return x t u d) (pos : 0 < d) :
    ∃ a b : Nat, a < b ∧ b ≤ 2^(size t u d) ∧
      ∀ k : Nat, x (-(d:Int)-a-k) = x (-(d:Int)-b-k) := by
  let key (a : Nat) := pack (fun r => x (-(d:Int)-a+r)) (size t u d)
  obtain ⟨a,b,lt,le,same⟩ :=
    Cascade.duplicate (2^(size t u d)) key (fun _ => pack_lt ..)
  have p (k : Nat) : ∀ r : Int, 0 ≤ r → r < size t u d →
      x (-(d:Int)-a-k+r) = x (-(d:Int)-b-k+r) := by
    induction k with
    | zero =>
      intro r lo hi
      have q := congrArg (fun w => Nat.testBit w r.toNat) same
      have small : r.toNat < size t u d := by omega
      simpa [key,pack_bit,small,show (r.toNat:Int)=r by omega] using q
    | succ k ih =>
      intro r lo hi
      by_cases zero : r=0
      · subst r
        rw [Int.add_zero,Int.add_zero]
        apply extend h pos (by omega) (by omega)
        intro j gt le'
        rw [show -(d:Int)-a-↑(k+1)+j = -(d:Int)-a-k+(j-1) by omega,
          show -(d:Int)-b-↑(k+1)+j = -(d:Int)-b-k+(j-1) by omega]
        exact ih _ (by omega) (by omega)
      rw [show -(d:Int)-a-↑(k+1)+r = -(d:Int)-a-k+(r-1) by omega,
        show -(d:Int)-b-↑(k+1)+r = -(d:Int)-b-k+(r-1) by omega]
      exact ih _ (by omega) (by omega)
  refine ⟨a,b,lt,le,fun k => ?_⟩
  have positive : 0 < size t u d := by unfold size;omega
  simpa using p k 0 (by decide) (by omega)

end Tail

namespace Memory.Route.Connect

theorem returns (u v : Bool) : Tail.Return (endless u v) 11 89 118 := by
  intro i hi
  rw [show i-↑(118:Nat) = -118+i by omega]
  exact recurrence u v i hi

/-- Identical tails for all four seeds. The right tail is all zeros.
Both the period and the left cutoff are independent of the inputs. -/
theorem fixed_tails :
    ∃ start period : Nat, 0 < period ∧ start + period ≤ 118+2^178 ∧
      ∀ u v : Bool,
        (∀ i : Int, i ≤ -(start:Int) →
          endless u v (i-period) = endless u v i ∧ endless u v i = endless false false i) ∧
        (∀ i : Int, 37 < i → endless u v i = false) := by
  obtain ⟨a,b,lt,le,eq⟩ := Tail.periodic (returns false false) (by decide)
  change b ≤ 2^178 at le
  refine ⟨118+a,b-a,by omega,by omega,fun u v => ⟨?_,right u v⟩⟩
  intro i lo
  have first := (inputs u v).2.2 i (by omega) (by omega)
  refine ⟨?_,first⟩
  rw [(inputs u v).2.2 (i-↑(b-a)) (by omega) (by omega),first]
  have p := eq (-118-(a:Int)-i).toNat
  rw [show -(↑(118:Nat):Int)-a-↑(-118-(a:Int)-i).toNat=i by omega,
    show -(↑(118:Nat):Int)-b-↑(-118-(a:Int)-i).toNat=i-↑(b-a) by omega] at p
  exact p.symm

end Memory.Route.Connect
end Rule30.PhaseReader
