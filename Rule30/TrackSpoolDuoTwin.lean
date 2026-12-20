import Rule30.TrackSpoolDuoCycle
import Rule30.TrackSpoolDuoStrikePin
import Rule30.DoubleRelayBobbinTrackTwinSource
import Rule30.DoubleRelayBobbinTrackTwinLive

/-! A complete instruction of every finite two-counter program.
The Twin encoding uses two token banks and one separator. It
admits arbitrary interleaving and padding, including the cells
that were left inert by earlier instructions. -/
namespace Rule30.TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 300000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
  {w : List (Twin.Cell (Fin n))}

def visible (x : Row) (z : Int) (m : Nat) :=
  observed (Twin.symbols n) (Twin.controller p) x z m

def tested := decide (Twin.value s (Twin.axis (p s.pc))=0)

theorem kind (e : Twin.Holds s w) :
    Track.kind (Twin.controller p) w=Twin.mode (p s.pc) := by
  obtain ⟨u,v,_,_,rfl⟩ := e
  exact Twin.loadedKind _ _ _ _

theorem terminal (e : Twin.Holds s w) :
    Track.kind (Twin.controller p) w=.halt ↔ Two.stopped p s := by
  rw [kind p s e,Two.stopped]
  cases p s.pc <;> simp [Twin.mode]

theorem second (e : Twin.Holds s w) (k : Twin.mode (p s.pc)=.prefix) :
    let c := Twin.controller p
    Track.kind c (Track.step c w)=.broadcast ∧
    (Track.step c w).any c.flag=tested p s := by
  obtain ⟨u,v,a,b,rfl⟩ := e
  have scan := Twin.split p s.pc u v (Twin.same a b _) k
  dsimp only at scan ⊢
  rw [Twin.tested a] at scan
  rw [scan.step,Twin.checkedKind]
  have held (u : Twin.Bank) :
      (u.map (Twin.Cell.held s.pc)).any (Twin.controller p).flag=false := by
    induction u with
    | nil => rfl
    | cons q u ih => rw [List.map_cons,List.any_cons,ih];rfl
  rw [Twin.checked,List.any_append,List.any_cons,held,held]
  simp [Twin.controller,Twin.flag,tested]

variable {x : Row} {z : Int}

def Installed (x : Row) (z : Int) (w : List (Twin.Cell (Fin n))) :=
  Duo.Installed (Twin.symbols n) (Twin.controller p) x z (frame w)

theorem causal (d : Installed p x z w) (e : Twin.Holds s w)
    (k : Twin.mode (p s.pc)=.prefix) :
    Strike.Responds (Twin.symbols n) (Twin.controller p) w x z (tested p s) := by
  have h := second p s e k
  rw [←h.2]
  exact Strike.witness (Twin.nonempty p) d (Twin.simulation p s w e).1
    (by rw [kind p s e,k];decide) h.1

theorem reached (d : Installed p x z w) (e : Twin.Holds s w) (l : ¬Two.stopped p s) :
    Reached (Twin.symbols n) (Twin.controller p) w (visible p x z (frame w).length)
      (Twin.duration p s) := by
  have h := (Twin.simulation p s w e).1
  have r : Track.kind (Twin.controller p) w≠.halt := fun k => l ((terminal p s e).mp k)
  rw [Twin.duration]
  split
  · rename_i k
    exact atTwo _ _ (Twin.nonempty p) d h r (by rw [(second p s e k).1];decide)
  exact atOne _ _ (Twin.nonempty p) d h r

theorem instruction (d : Installed p x z w) (e : Twin.Holds s w) (l : ¬Two.stopped p s) :
    let P := Twin.payload p
    let k := Twin.duration p s
    let f := visible p x z (frame w).length
    let v := Twin.advance p w
    f 0=(Twin.symbols n).input (Twin.controller p) w ∧
    iterateSource CTS.next (Switch.source P (f 0)) (pops P f k)=Switch.source P (f k) ∧
    Forecast.Front (Twin.symbols n) (Twin.controller p) v (f k) ∧
    Twin.Holds (Two.step p s) v ∧
    Twin.read v=some (Two.step p s) ∧
    v.length=w.length+Twin.Live.delta p s := by
  obtain ⟨a,b,c⟩ := reached p s d e l
  rw [Twin.command p s w e] at c
  have t := (Twin.instruction p s w e l).1
  exact ⟨a,b,c,t,Twin.decode t,Twin.Live.growth p s w e l⟩

end Rule30.TrackSpool.Duo.Twins
