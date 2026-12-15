import Rule30.DoubleRelayWireBoard

/-!
A fixed finite-patch encoder. Its only parameters are the numbers
of true and false symbols. The two exteriors, station and detector
are independent of both counts.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare hiding site
def origin := Rule30.Rotor.Front.Pair.Compass.Queue.Flare.site 0

def word (a y : Nat) := List.replicate a true++List.replicate y false
def width (w : List Bool) := room (w.count true) (w.count false)
def seed (w : List Bool) := input (width w) (w.count true) (w.count false)
def initial (w : List Bool) := begin (w.count true) (w.count false)
def length (w : List Bool) := (site (width w) (width w)-7).toNat

theorem counts (w : List Bool) : w.count true+w.count false=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [List.count_cons] <;> omega

theorem cost (w : List Bool) :
    ↑(length w)=site (width w) (width w)-7 ∧
    3*length w≤365*width w+456 ∧
    3*Window.date (horizon (width w))≤715*width w+939 ∧
    width w≤3*w.length+4 := by
  have u : horizon (width w)=13*width w := rfl
  have a : width w≤3*w.length+4 := by
    unfold width room count;have := counts w;omega
  have r := Window.bounds (horizon (width w))
  have p := Window.pinLarge (horizon (width w))
  unfold length site Window.center;omega

theorem equipped (w : List Bool) : Armed (seed w) origin := ready (Nat.le_refl _)

theorem last (w : List Bool) : East (seed w) (8+↑(length w)) := by
  rw [show 8+↑(length w)=site (width w) (width w)+1 by have := (cost w).1;omega]
  exact edge (Nat.le_refl _)

def encoder : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := origin
  data w := List.ofFn fun i : Fin (length w) => seed w (origin+↑i.val)

theorem row (w : List Bool) : encoder.row w=seed w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoder]
  split
  · rename_i h
    rw [(equipped w).1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin+↑(i-origin).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [(last w).far _ (by
    have : origin=9 := rfl
    omega)]
  simp [Period.read]

theorem install (w : List Bool) : sim.Rel (initial w) (encoder.row w) := by
  rw [row]
  exact init (supply (Nat.le_refl _))

theorem pair (a y : Nat) :
    let x := encoder.row (word a y)
    let t := Window.date (horizon (room a y))
    x=input (room a y) a y ∧
    (Halts (step table) (stopped table) (begin a y) ↔ Window.alarm.eventually x) ∧
    (Window.alarm.eventually x ↔ Column.detects x) ∧
    (Column.detects x ↔ (a+y)%2=0) ∧
    ((a+y)%2=0 → Column.initialPair x t ∧ Window.alarm.fires (run x t) ∧
      ∀ i<t, ¬Window.alarm.fires (run x i)) := by
  have u : encoder.row (word a y)=input (room a y) a y := by
    rw [row,seed,width];simp [word,List.count_replicate]
  rw [u];exact ⟨rfl,transfer (Nat.le_refl _)⟩

end Rule30.Two.Feedback.Five.Watch.Wire
