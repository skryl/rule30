import Rule30.LampStopBorrowToggleContactOctetFieldRollInput

/-!
A counterfactual with fixed physical coordinates. The high bit
generated on the final incoming register is at site −196607 in
every mode and at every delay. Flipping only this bit on the otherwise
silent input causes the first stationary event one full cycle later.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8500

def site : Int := 1-↑cycle
def strike (c : Bool) (k : Nat) :=
  change (Rule30.run (station c k c c) (previous c k)) site true

private theorem moved (v : Row) (s : Int) :
    Marker (shift v s) 3 ↔ Marker v (s+3) := by
  unfold Marker Has
  simp only [shift,show 29+3+s=29+(s+3) by omega,
    show ∀i:Nat,9+3+↑i+s=9+(s+3)+↑i from fun _=>by omega]

private theorem shown (c : Bool) (k t : Nat) :
    Marker (Rule30.run (station c k c c) t) 3 ↔
      Marker (frame (origin c k c c) t) (↑(date c k)-↑t) := by
  rw [station,transport,moved,show anchor c k-↑t+3=↑(date c k)-↑t by
    unfold anchor;omega]

private theorem markerSame (c : Bool) (k s : Nat) (l : s≤cycle) :
    Marker (Rule30.run (strike c k) s) 3 ↔
      Marker (Rule30.run (station c k c c) (previous c k+s)) 3 := by
  have eq (i : Int) (h : 12≤i) :
      Rule30.run (strike c k) s i=
        Rule30.run (station c k c c) (previous c k+s) i := by
    rw [run_add]
    apply light_cone
    intro j a _
    rw [strike,change,if_pos rfl,HiddenTile.Relay.put,if_neg (by unfold site;omega)]
  unfold Marker Has
  simp only [eq _ (by omega : (12:Int)≤29+3),
    show ∀i:Nat,Rule30.run (strike c k) s (9+3+↑i)=
      Rule30.run (station c k c c) (previous c k+s) (9+3+↑i) from
       fun _=>eq _ (by omega)]

private theorem translated (v : Row) :
    change (shift v (↑cycle-3)) site true=shift (change v (-2) true) (↑cycle-3) := by
  funext i
  simp only [change,if_true,shift,HiddenTile.Relay.put]
  rw [show site+(↑cycle-3)= -2 by unfold site;omega]
  by_cases g : i=site
  · rw [g,if_pos rfl,if_pos (by unfold site;omega)]
  rw [if_neg g,if_neg (by unfold site at *;omega)]

theorem signal (c : Bool) (k : Nat) :
    Rule30.run (strike c k) cycle 0=false := by
  have g := (forced (prepared c k) c k).2.2
  rw [strike,station,transport,show anchor c k-↑(previous c k)=↑cycle-3 by
      unfold anchor;rw [lastDate];omega,translated,transport,shift,
    show (0:Int)+(↑cycle-3-↑cycle)= -3 by unfold cycle;omega]
  exact g

theorem cause (c : Bool) (k : Nat) :
    let x := Rule30.run (station c k c c) (previous c k)
    let z := strike c k
    ¬rang (station c k c c) ∧ z site= !x site ∧ (∀r,r≠site → z r=x r) ∧
      (∀t,t<cycle → ¬fires (Rule30.run z t)) ∧ fires (Rule30.run z cycle) := by
  refine ⟨?_,?_,?_,?_,signal c k,?_⟩
  · rintro ⟨t,h⟩;exact quiet c k t h
  · simp [strike,change,HiddenTile.Relay.put]
  · intro r h;simp [strike,change,HiddenTile.Relay.put,h]
  · intro t l h
    have g := (markerSame c k t (by omega)).mp h.2
    rw [shown] at g
    exact early (west c k) false c c (by unfold count;omega)
      (by rw [←show date c k=time (count c k) by rfl,lastDate];omega) g
  rw [markerSame _ _ _ (Nat.le_refl cycle),←lastDate,shown,Int.sub_self]
  exact contact _ _ _ _ _

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
