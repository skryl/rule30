import Rule30.CompassBellApertureSevenSoundPortRivetLedgerSignal
import Rule30.CompassBellApertureSevenSoundPortRivetRailEdit

/-! Keep all past observations and the entire western panel when
the exposed data cell is cleared. The earlier front meets the
remaining program with the same phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)

variable {x : Row} {j r : Int} {s t n p : Nat} {bs : List Piece}

theorem Edge.after (h : Edge (frame x (s+t)) r p) :
    Edge (frame (run x s) t) (r+↑s) p := by
  intro i a
  have b := h i a
  rw [frame,run_add,show r+↑i+↑(s+t:Nat)=r+↑s+↑i+↑t by omega] at b
  exact b

theorem changed (a : At (run x s) j bs) (g : j-↑(Pace.width bs)=Pin.site (s+t) n-↑t)
    (p : (39+Pace.offset bs)%17=s%17) (l : t≤12+Pace.ticks bs+9) (m : (s+t)%17=9)
    (h : Pin.Prepared x (s+t) n)
    (e : ∀u<t,Edge (frame x (s+u)) (Pin.site (s+t) n-↑(s+t:Nat)) (s+u)) :
    Pin.Verdict (Pin.change x (j+21) s) (s+t) n (decide (t<12+Pace.ticks bs+9)) := by
  let y := Sentry.flip (run x s) (j+21)
  let b := j-↑(Pace.width bs)
  have first : Below y (run x s) b := by
    intro i q
    rw [show y=Sentry.flip (run x s) (j+21) from rfl,Sentry.flip,Tower.trial,
      if_neg (by unfold b at q;omega)]
  have pair (u : Nat) (v : u<12+Pace.ticks bs+9) :
      Edge (frame y u) b (s+u) := (carry a u v).period (by omega)
  have past (u : Nat) (v : u<t) : Edge (frame (run x s) u) b (s+u) := by
    have q := (e u v).after
    rwa [show Pin.site (s+t) n-↑(s+t:Nat)+↑s=b by unfold b;omega] at q
  have d := advance (t:=t) first (fun u v=>⟨s+u,pair u (by omega),past u v⟩)
  have ready : Pin.Ready (run y t) (Pin.base (s+t) n) := by
    intro i q
    rw [d i (by unfold b;unfold Pin.site at g;omega),←run_add]
    exact h i q
  have result := Rail.edited h ready
  have v : run y t (Pin.site (s+t) n)=decide (t<12+Pace.ticks bs+9) := by
    rw [show Pin.site (s+t) n=b+↑t by unfold b;omega]
    change frame y t b=_
    by_cases q : t<12+Pace.ticks bs+9
    · rw [decide_eq_true q];exact (pair _ q).leftBit m
    rw [decide_eq_false q,show t=12+Pace.ticks bs+9 by omega]
    exact arrived a
  rw [←v]
  exact result

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
