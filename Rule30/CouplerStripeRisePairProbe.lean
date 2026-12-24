import Rule30.CouplerStripeRisePairRound

/-! Two passive probes use the same route at different times.
The first leaves a mark with one stored bit. The second carries one
bit while walking all the way to this mark, even after an early miss. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def pair (x : Row) (s k : Nat) :=
  let y := Rule30.run x (s+k)
  let i := (↑s : Int)-↑k
  (y i, y (i+1))

def live (x : Row) (s : Nat) : Nat → Bool
  | 0 => true
  | k+1 => live x s k && (pair x s k).1 && (pair x s k).2

def decidePair (on left rightCell old : Bool) : Ordering :=
  if !on then .gt
  else if (left && rightCell) || (old && rightCell) then .lt
  else if rightCell == !old then .eq
  else .gt

def read (x : Row) (s k : Nat) (a : Bool) :=
  decidePair (live x s k) (pair x s k).1 (pair x s k).2 a

def Mark (x : Row) (s k : Nat) (a : Bool) :=
  Track.Trip x (tick s) 1 k a

variable {x : Row} {s k : Nat} {a : Bool}

theorem both (x : Row) (s k : Nat) :
    (pair x s k).1=true ∧ (pair x s k).2=true ↔
      Depth.waiting (right x s) k=true := Track.pair x s k

theorem liveIff (c : Track.Clock x s) (k : Nat) :
    live x s k=true ↔ Track.Live x s k := by
  induction k with
  | zero => exact ⟨fun _ => ⟨c,by intro v l;omega⟩,fun _ => rfl⟩
  | succ k ih =>
    rw [live,Bool.and_eq_true,Bool.and_eq_true,and_assoc,both,ih]
    constructor
    · rintro ⟨h,g⟩
      refine ⟨c,?_⟩
      intro v l
      by_cases w : v=k
      · rwa [w]
      exact h.2 _ (by omega)
    intro y
    exact ⟨⟨c,fun v l => y.2 v (by omega)⟩,y.2 k (by omega)⟩

theorem marked (p : Pivot.Enabled x) (l : 0<s) :
    ∃k a,Mark x s k a := by
  obtain ⟨_,j,b,h,g,_⟩ := visit p l
  exact ⟨j,b,Track.ride g.scan (by decide) (by omega)⟩

theorem Mark.valid (v : Mark x s k a) (p : Pivot.Enabled x) (l : 0<s) :
    8≤k ∧ Visit x (tick s) (spot k a) := by
  obtain ⟨_,j,b,h,g,_⟩ := visit p l
  obtain ⟨rfl,rfl⟩ := Track.unique v (Track.ride g.scan (by decide) (by omega))
  exact ⟨h,_,_,h,g,rfl⟩

theorem second (x : Row) (s k : Nat) :
    (pair x s k).2=Carrier.ray (right x s) k 1 := by
  rw [Depth.physical,show (↑s:Int)+1-↑k=↑s-↑k+1 by omega]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
