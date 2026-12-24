import Rule30.CouplerStripeSelectBankVoteEastResult

/-! A visit has its actual launch tick, slot and marker
side. The kth handoff is identified by its date on the real
transfer chain and its right-moving address. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Point where
  tick : Nat
  slot : Nat
  side : Bool

def Ready (x : Row) (p : Point) := Visit x p.tick p.slot p.side

def first (p : Point) := Rise.start p.tick p.slot p.side
def marker (p : Point) := Depth.spot p.slot p.side
def place (p : Point) (i : Nat) := Flow.site (Depth.slot p.slot) i

def date (x : Row) (j : Nat) (p : Point) (i : Nat) :=
  Flow.date x j (Depth.slot p.slot) (first p) i

def output (x : Row) (j : Nat) (p : Point) (i : Nat) :=
  Flow.output x j (Depth.slot p.slot) (first p) i

variable {x : Row} {j s n i : Nat} {p q : Point}

theorem existsPoint (h : Seed x j) (v : Clock x s) : ∃p,p.tick=s ∧ Ready x p := by
  obtain ⟨k,a,u⟩ := visit h v
  exact ⟨⟨s,k,a⟩,rfl,u⟩

theorem samePoint (h : Seed x j) (u : Ready x p) (v : Ready x q) (e : p.tick=q.tick) :
    p=q := by
  rcases p with ⟨s,k,a⟩
  rcases q with ⟨t,r,b⟩
  change s=t at e
  subst t
  obtain ⟨rfl,rfl⟩ := fixed h (show Visit x s k a from u) (show Visit x s r b from v)
  rfl

theorem level (p : Point) (i : Nat) : place p i= -2*↑p.slot-1-↑i := rfl

theorem atMarker (p : Point) : -2*↑p.slot≤marker p ∧ marker p≤ -2*↑p.slot+1 :=
  Depth.nearSpot _ _

theorem later (x : Row) (j : Nat) (p : Point) (i : Nat) : p.tick<date x j p i := by
  have l := Flow.afterStart x j (Depth.slot p.slot) (first p) i
  unfold date
  unfold first Rise.start Flow.begin Depth.finish at *
  omega

theorem monotone (x : Row) (j : Nat) (p : Point) (l : i≤n) :
    date x j p i≤date x j p n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (Flow.increasing ..))

theorem chain (h : Seed x j) (u : Ready x p) :
    Chain x j (Depth.slot p.slot) (first p) :=
  (continues h (launch h u)).chain

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
