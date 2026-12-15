import Rule30.ForwardLoomFunnelBridge

/-! The two sides are joined strictly below the chosen tap.
The clock on the joined row is calibrated at every depth. -/
namespace Rule30.ForwardLoom.Funnel.Bridge
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Ruler (frame)

variable (s : Bridge) {k : Nat} (l : k≤s.horizon) (E : Nat)

def clock (h : k≤s.horizon) (a : Nat) : Clock where
  x := s.initial k
  d := s.edge k
  P := cadence
  E := a
  H := by
    intro i u
    have g := s.room k
    rw [s.after _ _ i (by omega),s.upperEq _ i (by omega)]
    exact (Flare.Focus.age ref (s.phase+k)).H _ (by
      change ref.d≤_
      unfold edge at u
      omega)
  B j := witness (s.edge k) (cadence*2^j)
  L := changed (s.restored h) (s.edge k)

include l

theorem rows (m : Nat) (i : Int) (h : s.pin k≤i) :
    (s.clock l E).row m i=ref.row (s.phase+k+m) (i+s.offset k) := by
  rw [ref.add]
  exact s.after k (cadence*m) _ h

theorem selected (u : Nat) (q : u≤s.address) :
    (s.clock l E).tap u=ref.tap u-s.offset k := by
  have b : s.pin k≤ref.tap u-s.offset k := by
    have z : ref.tap s.address≤ref.tap u := by
      rcases Nat.eq_or_lt_of_le q with g|g
      · rw [g];omega
      exact Int.le_of_lt (ref.decreasing g)
    have p : s.pin k+s.offset k=ref.tap s.address := by unfold pin offset displacement;omega
    omega
  have e := ref.front (s.phase+k) u
  apply Rightmost.unique ((s.clock l E).change u)
  constructor
  · change (s.clock l E).row (2^u) _≠s.initial k _
    rw [s.rows l _ _ _ b,s.upperEq k _ b,Int.sub_add_cancel]
    exact e.1
  intro j h
  change (s.clock l E).row _ _=s.initial k _
  rw [s.rows l _ _ _ (by omega),s.upperEq k _ (by omega)]
  exact e.2 _ (by omega)

theorem location : (s.clock l E).tap s.address=s.pin k := by
  rw [s.selected l E _ (Nat.le_refl _)]
  unfold offset pin displacement
  omega

set_option maxRecDepth 4000 in
theorem table (m : Nat) : (s.clock l E).table m (s.initial k)=ref.table m ref.x := by
  apply Eq.trans _ (Flare.Focus.agedTable ref (s.phase+k) m)
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  have g := s.room k
  change frame (s.initial k) (cadence-1) (s.edge k+1+↑i.val)=_
  rw [s.after _ _ _ (by omega),show s.edge k+1+↑i.val+s.offset k=ref.d+1+↑i.val by
    unfold edge;omega]
  rfl

end Rule30.ForwardLoom.Funnel.Bridge
