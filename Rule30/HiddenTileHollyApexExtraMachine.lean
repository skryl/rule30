import Rule30.HiddenTileHollyApexExtraTimes
import Rule30.TagRelayApexBeaconLongRun

/-! Each visit carries the queue label in a rotating physical
alphabet. Two merger slots implement the equal successors of
the current five-pop transition. Phase five remains fixed. -/
namespace Rule30.TagRelay.Apex.Bank.Extra
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.TagRelay.Sixteen.Switch (slot Program)
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def pickup : Program := [.spin 14]
def drift : Program := [.spin 35]
def mark : Nat → Nibble → Nibble
  | 0,v => Bridge.station pickup (phase v)
  | k+1,v => Bridge.station drift (mark k v)

theorem driftInjective (v w : Nibble) :
    Bridge.station drift v=Bridge.station drift w ↔ v=w := by decide +revert +kernel

theorem markInjective (k : Nat) (v w : Nibble) : mark k v=mark k w ↔ v=w := by
  induction k with
  | zero => decide +revert +kernel
  | succ k ih => rw [mark,mark,driftInjective,ih]

theorem zero (k : Nat) : mark k 0=5 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mark,ih];rfl

theorem live (k : Nat) (v : Nibble) : mark k v=5 ↔ v=0 := by
  rw [←zero k,markInjective]

def lane (k : Nat) (v : Nibble) := Cross.arrive (mark k v)
def card (k : Nat) (m : Change) := slot true (lane k m.1) (lane k m.2)
def scriptAt (k : Nat) := card k (rules k).1 ++ card k (rules k).2 ++ drift
def period := 86027
def program : Stream.Program := fun k => Bridge.command (scriptAt k)
def supply (k : Nat) := Stream.tape program k
def Visit (x : Row) (k : Nat) (v : Nibble) :=
  Ready x (supply k) (mark k (label v k))

theorem pair (k : Nat) (r : Change) (v : Nibble) :
    Rule30.TagRelay.Sixteen.Switch.eval (card k r) (lane k v)=lane k (replace r v) := by
  have h : lane k v=lane k r.1 ↔ v=r.1 := by
    rw [lane,lane,(by decide +kernel : ∀a b : Nibble,Cross.arrive a=Cross.arrive b ↔ a=b),
      markInjective]
  simp only [card,Rule30.TagRelay.Sixteen.Switch.on_slot,Rule30.TagRelay.Sixteen.Switch.change,h]
  by_cases a : v=r.1 <;> simp [replace,a]

theorem action (k : Nat) (v : Nibble) :
    Bridge.station (scriptAt k) (mark k v)=mark (k+1) (update k v) := by
  rw [Bridge.station,scriptAt,Rule30.TagRelay.Sixteen.Switch.eval_append,
    Rule30.TagRelay.Sixteen.Switch.eval_append,←lane,pair,pair]
  rfl

theorem geometry (k : Nat) : Bridge.date (scriptAt k)=period ∧ Bridge.gap (scriptAt k)=6889 := by
  simp only [Bridge.date,Bridge.gap,scriptAt,card,Rule30.TagRelay.Sixteen.Switch.ticks_append,
    Rule30.TagRelay.Sixteen.Switch.distance_append,
    (Rule30.TagRelay.Sixteen.Switch.cost true _ _).1,
    (Rule30.TagRelay.Sixteen.Switch.cost true _ _).2]
  exact ⟨rfl,rfl⟩

theorem stable (k : Nat) (l : 19≤k) : scriptAt k=scriptAt 19 := by
  simp only [scriptAt,quiet k l,quiet 19 (by decide),idle,card,lane,zero]

theorem fits (k : Nat) : Beacon.Long.Fits 56 (program k) := by
  intro x y i g
  change Ready x (Bridge.drive (scriptAt k) y) i at g
  change Beacon.Long.Frame 56 x (Bridge.date (scriptAt k)) i
  rw [Bridge.drive,Cross.issue,(geometry k).2] at g
  rw [(geometry k).1]
  exact Beacon.Long.standard g (by decide) (by decide) (by decide) (by decide)

theorem timeline (v : Nibble) (k : Nat) :
    Stream.clock program k=period*k ∧
    Stream.state program (mark 0 v) k=mark k (label v k) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Stream.clock,Stream.state,ih.1,ih.2,Nat.mul_succ,label]
    exact ⟨congrArg _ (geometry k).1,action _ _⟩

end Rule30.TagRelay.Apex.Bank.Extra
