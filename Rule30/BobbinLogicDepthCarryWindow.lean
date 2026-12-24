import Rule30.BobbinLogicDepthCarryMarker
import Rule30.BobbinLogicDepthCarryFlag

/-! The reset leaves a report on four successive moving cells. Only two snapshots are used. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

def atSite (z : Row) (r d : Nat) := Rule30.run z r (↑r + atDepth d)

def setting (z : Row) (r d : Nat) := gate
  (atSite z r (d+1)) (atSite z r (d+2)) (atSite z r (d+3))

def Report (z : Row) (q t d : Nat) :=
  let r := q+t
  let f := setting z (r-2) d
  f=setting z q d ∧ atSite z r (d+4)=(atSite z (r-2) (d+4) ^^ f)

theorem atEpoch (z : Row) (p n t d : Nat) :
    cell (epoch z p n) t d = atSite z (p*n+t) d := physical _ _ _ _ _

theorem flagAt (z : Row) (p n t d : Nat) :
    flag (epoch z p n) t d=setting z (p*n+t) d := by
  rw [flag,atEpoch,atEpoch,atEpoch];rfl

theorem raw (k n : Nat) {z : Row} (g : Admits false false (depth false false k) z) :
    let d := depth false false k
    let q := resetTick k n
    let t := Launch.duration k
    let w := turn false false (period k) d
    Report z q t d ∧ setting z (q+t-2) d=setting z (beginAt k n+w) d := by
  have a := minimum k
  have h := atArrival (Trace.rank false false k).2.2 g n a
  dsimp only at h
  rw [flagAt,flagAt,flagAt,atEpoch,atEpoch] at h
  dsimp only [Report,resetTick,beginAt,Launch.duration,Trace.time]
  rw [show period k*(2*n+1)+period k+lag (depth false false k)-2 =
      period k*(2*n+1)+(period k+(lag (depth false false k)-2)) by unfold lag;omega,
    Nat.add_assoc (period k*(2*n+1)) (period k) (lag _)]
  exact ⟨⟨h.1,h.2.2⟩,h.2.1⟩

/-- After locking on to the first answer, look only at offsets
+1, 0, −1, −2 from its continuation. -/
def nearby (z : Row) (s t r : Nat) (i : Int) :=
  Rule30.run z r (line s t r+i)

theorem physicalWindow {s t : Nat} (h : Event s t) (z : Row) (q : Nat)
    (v : Report z q t (Launch.distance s t)) :
    let r := q+t
    let old := nearby z s t (r-2)
    let now := nearby z s t r
    let f := gate (old 1) (old 0) (old (-1))
    f=setting z q (Launch.distance s t) ∧ now (-2)=(old (-2) ^^ f) := by
  have m (r : Nat) (j : Nat) :
      nearby z s t r (2-↑j) = atSite z r (Launch.distance s t+j) := by
    rw [nearby,track h,atSite]
    congr 1
    unfold atDepth
    omega
  have b (r : Nat) : nearby z s t r 1=atSite z r (Launch.distance s t+1) := m r 1
  have c (r : Nat) : nearby z s t r 0=atSite z r (Launch.distance s t+2) := m r 2
  have d (r : Nat) : nearby z s t r (-1)=atSite z r (Launch.distance s t+3) := m r 3
  have e (r : Nat) : nearby z s t r (-2)=atSite z r (Launch.distance s t+4) := m r 4
  dsimp only
  rw [b,c,d,e,e]
  exact v

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
