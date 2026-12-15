import Rule30.HiddenTileIvyWave

/-! The observed column belongs to the outgoing trajectory
before the command map. An occupied writer or child change
therefore suppresses that same column report. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older newer)
open Twig (Map Feed Strike state)
open Fir (view)

def Gate (r : Nat → Row) (i : Slot) :=
  ∀t,t≤horizon → r (gate+t) probe=wave i t

variable {x y : Row} {i : Slot} {m : Map} {f : Feed} {n k d j : Nat} {b : Bool}

theorem Flight.sensed {r : Nat → Row}
    (h : Flight (view (r 23509) (-15976)) 16999 i m y)
    (a : ∀t,r (23509+t)=run (r 23509) t) : Gate r i := by
  intro t l
  have z := h.launch.free.response l
  rw [releaseAt,Fir.view_run,←run_add,Fir.view_run,←a,view,view] at z
  rw [gate,probe,show 24452+t=23509+(943+t) by omega]
  exact z

theorem Home.sensed (g : Home x i m y) : Gate (run x) i := by
  have h : Flight (view (run x 23509) (-15976)) 16999 i m y := ⟨by decide,g.start.output⟩
  exact Flight.sensed h (fun _ => run_add ..)

theorem Home.suppressed (g : Home x (Willow.pair true b) m y) (s : Strike d j) :
    Gate (Twig.change x d j) (Willow.pair false b) := by
  have h : Flight (view (Twig.change x d j 23509) (-15976)) 16999 (Willow.pair false b) m y :=
    ⟨by decide,g.start.veto s⟩
  have a : 15977+d≤23509 := by rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  exact Flight.sensed h (fun t => Pine.afterEdit _ _ t a _ _)

theorem Aligned.signals (g : Aligned x f n i) : Signals (run x) (state f n i) := by
  intro k t l
  rw [Nat.add_assoc,run_add]
  exact (g.after k).ready.sensed t l

theorem Aligned.pulse (g : Aligned x f n i) (k : Nat) :
    run x (194945*k+24483) (-16856)=value x k := by
  have q := g.signals k 31 (by decide)
  rw [wave.signal] at q
  rw [g.data]
  exact q

end Rule30.HiddenTile.Ivy
