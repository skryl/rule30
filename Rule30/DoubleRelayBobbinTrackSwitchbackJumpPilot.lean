import Rule30.DoubleRelayBobbinTrackSwitchbackJumpHear
import Rule30.DoubleRelayBobbinTrackSwitchbackSkipSteer

/-! The common generated source also plugs into the programmable
pin controller. All original command readings are retained, as is the
single-cell intervention precisely on the generated head. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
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
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}
namespace Pilot
open Rotor.Front.Pair.Compass
open Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Penta
open Penta.Bridge (source raw q)

def launch (w : Program) (b : Bool) : Row := fun i =>
  if i< -1638 then contact true (tape (w 0) (wire w 1)) (i+1638)
  else run (source b) 7163 i

def board (w : Program) (b : Bool) :=
  repair (source b) 7163 (-1639) (launch w b)

theorem fit (w : Program) (b : Bool) :
    run (board w b) 7163=launch w b ∧
      ∀u≤(7163:Nat),∀i>(-1639:Int)-↑(7163:Nat)+↑u,run (board w b) u i=run (source b) u i := by
  apply restore
  intro i l
  exact if_neg (by omega)

theorem region (w : Program) (b : Bool) (u : Nat) (j : Int) (l : -8801≤j-↑u) :
    run (board w b) u j=run (source b) u j := by
  apply light_cone
  intro i p _
  have q := (fit w b).2 0 (by omega) i (by omega)
  rw [run,run] at q
  exact q

theorem own (w : Program) (b : Bool) (i : Int) (l : -8801≤i) :
    board w b i=Skip.Pilot.board id b i := by
  have a := region w b 0 i (by omega)
  rw [Skip.Pilot.region id b 0 i (by omega) |>.symm,run,run] at a
  exact a

/-- Any one reference tape suffices for the entire controller. -/
theorem shared (w : Program) (i : Int) (l : i< -27 ∨ 1<i) :
    board w false i=board w true i := by
  by_cases h : -8801≤i
  · rw [own _ _ _ h,own _ _ _ h,Skip.Pilot.shared _ _ l]
  let tail := fun i : Int => contact true (tape (w 0) (wire w 1)) (i+1638)
  have common (b : Bool) :
      DoubleRelay.Bobbin.Track.Quiet.Dock.west 7163 (Pin.past (source b) 7163 (-1638))
        (-1639) tail i=board w b i := by
    apply DoubleRelay.Bobbin.Track.Quiet.Dock.solve
    · intro p u
      rw [(fit w b).1,launch,if_pos (by omega)]
    · intro s
      simp only [Pin.past,Beam.past,show (-1639:Int)+1= -1638 by decide]
      rw [(fit w b).2 _ (by omega) _ (by omega),(fit w b).2 _ (by omega) _ (by omega)]
    omega
  rw [←common false,←common true,Penta.Bridge.strict]

theorem retained (w : Program) (b : Bool) : Veil.Past.Retains q (raw b) (board w b) 2 := by
  intro j l u
  have g : -27≤q.tap (Veil.rank j) := by
    have v : q.tap (Veil.rank 2)= -27 := Penta.Bridge.taps 2
    rcases Nat.eq_or_lt_of_le l with rfl|a
    · rw [v];exact Int.le_refl _
    exact v ▸ Int.le_of_lt (q.decreasing (show Veil.rank j<Veil.rank 2 by
      unfold Veil.rank;omega))
  let z := q.tap (Veil.rank j)+↑(q.P*u)
  change run (board w b) (q.P*u) z=run (raw b) (q.P*u) z
  rw [region _ _ _ _ (by unfold z;omega),Penta.Bridge.keep _ _ _ (by unfold z;omega)]

theorem generated (w : Program) (b : Bool) : run (board w b) 2776 2749=b := by
  rw [region _ _ _ _ (by decide),Penta.Bridge.keep _ _ _ (by decide),Penta.Bridge.same]

def receiver (w : Program) (b : Bool) := view (run (board w b) 7163) (-1862)
def toggled (w : Program) (b : Bool) :=
  view (run (veto (board w b) 2776 2749) 4387) (-1862)

theorem ready (w : Program) (b : Bool) : Open w 0 (receiver w b) true := by
  intro i l
  rw [view,receiver,view,(fit w b).1,launch,show site true=224 by rfl,
    if_pos (by omega),show (-1862:Int)+(224+i)+1638=i by omega]

theorem pin (w : Program) (b : Bool) : receiver w b (site true)=b := by
  rw [receiver,view,show (-1862:Int)+site true= -1638 by rfl,
    region _ _ _ _ (by decide),Penta.Bridge.result]

theorem switched (w : Program) (b : Bool) :
    Open w 0 (toggled w b) true ∧ toggled w b (site true)=(!b) := by
  have g : Pin.Passage.Open (board w b) 2776 2749 4387 := by
    intro u l
    rw [region _ _ _ _ (by omega),Penta.Bridge.gates b u l]
  refine ⟨fresh (ready w b) ?_,?_⟩
  · intro j l
    rw [toggled,receiver,view,view,←Pin.Passage.splice,←run_add]
    rw [show site true=224 by rfl] at l
    exact Pin.Passage.west (by omega)
  have h := Pin.Passage.carries g (Nat.le_refl 4387)
  rw [toggled,view,←Pin.Passage.splice,←run_add,
    show (-1862:Int)+site true=2749-↑(4387:Nat) by decide,h]
  rw [show (2776:Nat)+4387=7163 by decide,
    show (2749:Int)-↑(4387:Nat)= -1638 by decide,region _ _ _ _ (by decide),Penta.Bridge.result]

end Pilot
end Rule30.TrackChime.Switchback.Fork.Jump
