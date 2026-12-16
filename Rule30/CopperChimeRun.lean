import Rule30.CopperChimeFixed

/-! All authenticated openings of the same physical moving execution. A one-cell intervention on the selected marker suppresses the downstream hit forever and destroys every old-head parse. -/
namespace Rule30.Copper.Chime
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
open CopperGuard.Two (hitAt)
variable (i : Nat)
local notation "q" => socket p w i
local notation "v" => input w
theorem cadence (k : Nat) : aligned ((q).time v k) ↔ Flagged p w k :=
  timed p w k _ (notZero (q).power)

theorem reads (k : Nat) (h : live (program p) v k) : (q).reads v k :=
  (q).genuine _ h

theorem execute (k : Nat) (h : live (program p) v (k+1)) :
    let c := (q).sender v
    let u := (q).strobe v k
    (q).reads v k ∧ ∃ d, 0<d ∧
      (∀ n, Move c (Queue.Fast.shape (program p)) (c.row u) n ↔ n=d) ∧
      u+d=(q).strobe v (k+1) ∧ Queue.Binary.State c (CTS.next (current p w k)) (u+d) :=
  (q).advance v h

theorem physical (k : Nat) (r : Int) :
    frame (x p w i) ((q).time v k) (r-(q).station)=
      ((q).sender v).row ((q).strobe v k) r :=
  (q).physical v _ r

theorem events : Prism.Yes p w ↔ ∃ k, (q).reads v k ∧ aligned ((q).time v k) := by
  constructor
  · intro h
    obtain ⟨k,a⟩ := (heard p w).mp h
    have e := (registration p w _).mp a
    have g : live (program p) v (k+1) := (meets p w e).1
    exact ⟨k,reads p w i k (fun j l => g j (by omega)),(cadence p w i k).mpr e⟩
  rintro ⟨k,_,a⟩
  obtain ⟨j,_,e⟩ := (cadence p w i _).mp a
  exact Prism.honest p w e

theorem diagnostic (h : Flagged p w i) :
    let y := (q).edit v
    run ((q).seed v) (q).tick ((q).port+31)=false ∧
      (∀ t, ¬hit (run y t) (q).station) ∧
      ∀ k u, ¬parse ((q).sender v) (q).width
        (fun j => y (j+↑(q).tick)) k (false::u)=true := by
  have a := meets p w h
  have g : Coupler.Panel ((q).edit v) (q).port := by
    apply ((q).panel v).free
    intro s l
    rw [Socket.edit,Copper.flip,if_neg (by omega)]
  have b : (q).edit v ((q).port+31)=true := by
    rw [Socket.edit,Copper.flip,if_pos rfl,(q).contact a];rfl
  exact ⟨(q).contact a,fun t => (g.block b).1 (q).links t,(q).erased a⟩

theorem watch (j : Nat) :
    Failed (run (x p w (command j))) 0 ↔ Prism.Mark p w j := by
  let r := socket p w (command j)
  have g := r.panel v
  rw [installed,Socket.start,Copper.centered,Socket.station,
    Copper.inTime g (Copper.clean g.1 r.reserved),latch,emphasis]

end Rule30.Copper.Chime
