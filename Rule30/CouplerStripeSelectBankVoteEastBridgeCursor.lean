import Rule30.CouplerStripeSelectBankVoteEastBridgeJoin

/-! The physical guard cursor supplies the whole west end
of the delivered interval. At arrival the value is current.
One tick before arrival it has not reached that cell. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {j n u v : Nat} {p : Point}

theorem moves (x : Row) (i : Int) (s : Nat) (l : u≤v) :
    Flow.cursor x i s v≤Flow.cursor x i s u := by
  induction l with
  | refl => exact Int.le_refl _
  | step _ ih => rw [Flow.cursor];split <;> omega

theorem held (g : Chain x j (Depth.slot p.slot) (first p)) (n : Nat) :
    Flow.cursor x (Depth.slot p.slot) (first p) (date x j p (n+1)-1-first p)=place p n := by
  let d := Flow.date x j (Depth.slot p.slot) (first p) n
  let w := Flow.pause x j (Depth.slot p.slot) (first p) n
  have v : first p≤d := Flow.afterStart ..
  have e : Flow.First x (place p n) (first p+(d-first p)) w := by
    rw [Nat.add_sub_of_le v]
    exact (g.issued n).toFirst
  have f : Flow.cursor x (Depth.slot p.slot) (first p) (d-first p)=place p n := g.path n
  have r : date x j p (n+1)-1-first p=d-first p+w := by
    rw [date,Flow.nextDate,Flow.endAt]
    change d+w+1-1-first p=d-first p+w
    omega
  rw [r]
  exact Flow.waitPath f e w (Nat.le_refl _)

def frontier (x : Row) (p : Point) (t : Nat) :=
  Flow.cursor x (Depth.slot p.slot) (first p) (t-1-first p)

theorem done (g : Chain x j (Depth.slot p.slot) (first p)) (l : first p<u) (n : Nat) :
    date x j p n<u ↔ frontier x p u≤place p n := by
  constructor
  · intro v
    have e : Flow.cursor x (Depth.slot p.slot) (first p) (date x j p n-first p)=place p n :=
      g.path n
    rw [←e]
    exact moves _ _ _ (by omega)
  intro z
  cases n with
  | zero => exact l
  | succ n =>
    by_cases b : date x j p (n+1)<u
    · exact b
    have y := held (p:=p) g n
    have v : place p n≤frontier x p u := by
      rw [←y]
      exact moves _ _ _ (by omega)
    rw [level] at z v
    omega

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
