import Rule30.DoubleRelayBobbinTrackSwitchbackSync
import Rule30.HiddenTileBirchTail

/-! The entire western supply shared by one controller is ultimately
periodic, independent of the exposed bit and arbitrary eastern data.
Only one fixed western row is used for the whole infinite run. -/
namespace Rule30.TrackChime.Switchback
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
variable {l h : State} {x y : Row}

theorem recurring (a : Open l h x) :
    Birch.Returns (view x (-1)) 30420 43416 := by
  intro i v
  have u := short a
  have w := turn u
  rw [Fir.view_run,Fir.view_run,view,view,run_add]
  exact (w.base _ (by omega)).trans (u.base _ (by omega)).symm

theorem exterior (l h : State) :
    ∃a p,0<p ∧ a+p≤2^(2*(30420+43416))+1 ∧
      ∀y,Open l h y → Birch.Exterior y a p := by
  let x := install l h false (fun _=>false)
  have q : Open l h x := ready _ _ _ _
  obtain ⟨a,p,d,f,g⟩ := (recurring q).exterior (by decide)
  refine ⟨a+1,p,d,?_,?_⟩
  · rw [Nat.add_right_comm]
    exact Nat.add_le_add_right f 1
  intro y b k
  have e := g k
  rw [view,view,show (-1:Int)+(-1-↑(a+k+p))= -1-↑(a+1+k+p) by omega,
    show (-1:Int)+(-1-↑(a+k))= -1-↑(a+1+k) by omega] at e
  exact (shared b q (by omega)).trans (e.trans (shared q b (by omega)))

theorem active {s : State} (a : ReadyAt .ask .ask x s) : Cycle.Active x 43416 := by
  refine ⟨by decide,fun i k=>((turn a).base i k).trans (a.base i k).symm,?_⟩
  intro n
  have b := visit a n
  have q : ∀s : State,25<span (label s) := by intro s; cases s <;> decide +kernel
  have d : ∀s : State,∀v : Bool,(code (label s)).testBit 25 ≠
      (code (label (next .ask .ask s v))).testBit 25 := by intro s; cases s <;> decide +kernel
  refine ⟨0+↑(25:Nat),by decide,by decide,?_⟩
  rw [run_add,←b.word _ (q _),←(turn b).word _ (q _)]
  exact d _ _

end Rule30.TrackChime.Switchback
