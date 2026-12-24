import Rule30.BobbinLogicDepthCarryPredict

/-! The enable survives to the last pair. It certifies that a second answer will arrive on a neighboring cell one or two ticks later. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

open Depth.Trace Depth.Trace.Launch

variable {z : Row} {a b : Bool} {p d : Nat}

theorem keepEnable (rec : Record (program a b) p d) (g : Admits a b d z)
    (n v : Nat) (l : 2*v ≤ d) :
    let w := epoch z p (2*n+1)
    cell w (p+v) (d+1)=cell w p (d+1) := by
  dsimp only
  induction v with
  | zero => rfl
  | succ v ih =>
    obtain ⟨u,c,e⟩ := quiet rec g n v (by omega)
    rw [←Nat.add_assoc,Range.left _ _ _ u,c,e,ih (by omega)]
    simp

theorem enableAt (k n : Nat) (g : Admits false false (depth false false k) z) :
    let i := depth false false k+1
    let q := resetTick k n
    atSite z (q+Launch.duration k-2) i = Bridge.east z q (atDepth i) := by
  have a := minimum k
  have h := keepEnable (Trace.rank false false k).2.2 g n (lag (depth false false k)-2)
    (by unfold lag;omega)
  dsimp only at h
  rw [atEpoch,atEpoch,valueAt z (_*(2*n+1)+period k)] at h
  dsimp only [resetTick,beginAt,Launch.duration,Trace.time]
  rw [show period k*(2*n+1)+period k+lag (depth false false k)-2 =
      period k*(2*n+1)+(period k+(lag (depth false false k)-2)) by unfold lag;omega]
  exact h

theorem accept (k n : Nat) (g : Admits false false (depth false false k) z) :
    let d := depth false false k
    let q := resetTick k n
    atSite z (q+Launch.duration k-2) (d+1)=true ↔
      Input.Mark (Bridge.east z q) (d+1) := by
  dsimp only
  rw [enableAt k n g]
  exact ⟨fun h => ⟨by omega,h,fun i l v => nextClear k n g i l (by omega)⟩,fun h => h.one⟩

def extra (d : Nat) := if value d then 1 else 2

theorem neighbor (z : Row) (q d : Nat) :
    firstAnswer (Bridge.east z q) (d+1) = atSite z (q+lag d+extra d) (d+3) := by
  have h : lag (d+1)+1 = lag d+extra d := by
    unfold extra lag value
    split <;> simp_all <;> omega
  rw [firstAnswer,cell,Bridge.add,valueAt,h,← Nat.add_assoc q]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
