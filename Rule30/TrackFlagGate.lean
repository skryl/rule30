import Rule30.ForwardLoomB75DiagonalWatch
import Rule30.TrackChimeCycle

/-! A stationary B75 receiver that keeps changing even after latching.
A single repeated western command reads the real site-17 input.
The change at every return makes the same circuit a Fast.Clock source. -/
namespace Rule30.TrackFlag
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open ForwardLoom.B75.Diagonal (encode sample result issue plate regenerated pad
  inverse back cost tiny flag)
open TrackChime.Trio (State)
open TrackChime.Beat (silent empty)
open TagRelay.Sixteen.Switch (Table)
open Beacon (Blank)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- States 0,1 alternate while waiting. After the first high the pair is 2,3.
The old parity is always complemented, including on initial acceptance. -/
def advance (s : State) (b : Bool) : State :=
  if s=0 then (if b then 3 else 1) else
  if s=1 then (if b then 2 else 0) else
  if s=2 then 3 else 2

def recover (on : Bool) (i : Nibble) : State :=
  if i=12 then 1 else if i=10 then (if on then 3 else 1) else if i=13 then 0 else
  if i=6 then (if on then 2 else 0) else if i=5 then 2 else 3

theorem decode (on : Bool) (s : State) (b : Bool) :
    recover on (result (encode s) b)=advance s (on && b) := by decide +revert +kernel

def chart (on : Bool) : Table := fun i => inverse (encode (recover on i))

theorem update (on : Bool) (s : State) (b : Bool) :
    Sequence.eval pad (chart on (result (encode s) b))=encode (advance s (on && b)) := by
  rw [chart,back,decode]

def slot (on : Bool) (y : Row) := issue ((Bridge.compile (chart on)).tape (Sequence.lay pad y))

variable {on : Bool} {x y : Row} {i : Nibble} {s : State} {t : Nat}

theorem same {j : Int} (a : j<0) (g : ∀k : Int,j+1048576≤k → k<0 → x k=y k) :
    slot on x j=slot on y j := by
  apply ForwardLoom.B75.Diagonal.same a
  intro u q b
  apply (Bridge.compile (chart on)).same b
  intro v d c
  apply Sequence.same pad c
  intro k e f
  rw [cost] at e
  change u+↑(541678:Nat)≤v at d
  exact g _ (by omega) f

theorem step (g : Ready x (slot on y) (encode s)) :
    Ready (run x 1048576) y (encode (advance s (on && sample x))) := by
  have d := Sequence.send (Bridge.update (chart on) (regenerated g))
  rw [←run_add,←run_add,update,cost] at d
  exact d

theorem blank (g : Ready x (slot on y) i) : Blank x :=
  empty (z:=plate) (n:=1081) (y:=(Bridge.compile (chart on)).tape
    (Sequence.lay pad y)) g (by decide)

theorem detector (g : Ready x (slot on y) (encode s)) (b : Blank (run x 1048576))
    (dense : Bool) (a : t<1048576) :
    test count dense x t ↔ s=3 ∧ t=15679 := by
  have u := regenerated g
  have d := Bridge.update (chart on) u
  have f := Beacon.Long.complete (chart on) u
  change Beacon.Long.Frame count (run x 13570) 541678 (result (encode s) (sample x)) at f
  have e := silent tiny d (by rw [←run_add,←run_add,cost]; exact b) dense
  by_cases j : t<13570
  · exact iff_of_false (fun v => Beacon.Long.gap v j (by unfold count;omega) f.blank) (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
  rw [Beacon.Long.shift]
  by_cases k : v<541678
  · rw [f.exact e.1 _ k,flag]
    exact and_congr_right (fun _ => by omega)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt k)
  rw [Beacon.Long.shift]
  exact iff_of_false (e.2 w (by rw [cost];omega)) (by omega)

end Rule30.TrackFlag
