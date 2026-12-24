import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixResult

/-! Store a free word immediately east of the scan
fixture. Two more cells, initially 01, supply the first guard
and a permanent high for the transfer chain. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def high (n : Nat) := n+33
def start (n : Nat) : Int := ↑n+31

def base (n : Nat) : Row := fun i =>
  if i≤31 then Depth.base true i else decide (i=↑(high n))

def load (w : Nat → Bool) (n : Nat) :=
  Flow.encode (base n) (high n) (start n) 0 w n

structure Layout (x : Row) (n : Nat) : Prop where
  seed : Seed x (high n)
  guard : x (start n+1)=false

structure Holds (x : Row) (w : Nat → Bool) (n : Nat) : Prop extends Layout x n where
  patch : Flow.Patch x (base n) (start n) n
  bits : Flow.Fits x (high n) (start n) 0 n w

variable {x y : Row} {n : Nat} {w u : Nat → Bool}

theorem room (n : Nat) : start n+1<↑(high n) := by unfold high start;omega

theorem blank (n : Nat) : Layout (base n) n := by
  refine ⟨⟨fun _ l => by rw [base,if_pos l],by unfold high;omega,?_,?_⟩,?_⟩
  · rw [base,if_neg (by unfold high;omega),decide_eq_true rfl]
  · intro i l
    rw [base,if_neg (by unfold high at l;omega),decide_eq_false (Int.ne_of_gt l)]
  rw [base,if_neg (by unfold start;omega),decide_eq_false (Int.ne_of_lt (room n))]

theorem layout (v : Flow.Patch x (base n) (start n) n) : Layout x n := by
  have g := (blank n).seed
  have z := room n
  refine ⟨⟨fun i l => ?_,g.size,?_,?_⟩,?_⟩
  · rw [v i (Or.inl (by unfold Flow.site start;omega)),g.west i l]
  · rw [v _ (Or.inr (by omega)),g.last]
  · intro i l
    rw [v _ (Or.inr (by omega)),g.east i l]
  rw [v _ (Or.inr (by omega)),(blank n).guard]

theorem loaded (w : Nat → Bool) (n : Nat) : Holds (load w n) w n := by
  obtain ⟨v,z⟩ := Flow.compiled (beacon (blank n).seed) (room n) 0 n w
  exact ⟨layout v,v,z⟩

theorem unchanged (a : Holds x w n) (b : Holds y u n) (i : Int)
    (l : i≤31 ∨ start n<i) : x i=y i := by
  have f : i≤Flow.site (start n) n ∨ start n<i := by unfold Flow.site start at *;omega
  rw [a.patch _ f,b.patch _ f]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
