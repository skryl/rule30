import Rule30.BobbinLogicReturnCyclerTwinStreamPorts

/-! The rightmost test controls the lap. It consumes its own copies,
converts the selected history to its rotation and leaves no payload.
All remaining tests are dormant to its left. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 22000

def counted (d : Digit) : Template :=
  .append (.append (.text (Drift.convert (zeros 64) (0::row d) [])) .copy)
    (.text (Drift.convert (0::row d) (zeros 64) []))

def release : Cell → Template
  | .fixed u => .text (cover 64 u)
  | .count d => counted d
  | .live => .copy
  | .join x y => .append (release x) (release y)

theorem releaseOK (v : Word) (c : Cell) :
    Sends (zeros 64) (render v (release c)) (zeros 64) (material (invert v) c) := by
  induction c with
  | fixed u => exact covered _ _
  | count d =>
    have l : (zeros 64).length=(0::row d).length := rfl
    have x : Sends [0] (bank v) [0] (bank (invert v)) := by
      induction v with
      | nil => exact Sends.empty _
      | cons i v ih =>
        have j : Sends [0] [numeral i] [0] [numeral (!i)] := by cases i <;> exact ⟨rfl,rfl⟩
        exact j.join ih
    have a := (Drift.realizes _ _ [] l).join (x.thenRun (train d (invert v)))
    have b := a.join (Drift.realizes _ _ [] l.symm)
    rw [List.nil_append,List.append_nil] at b
    exact b
  | live =>
    rw [material,twice]
    exact keep _ (Or.inl rfl)
  | join _ _ i j => exact i.join j

def event (a : Digit) :=
  Template.append (.append (.text front) (release (trigger a))) (.text finalWord)

theorem eventOK (a : Digit) (v : Word) :
    let b := bit a v
    Sends (quiet b) (render v (event a)) (rotated (quiet b)) [] := by
  have i : bit a (invert v)=bit a v := by rw [bit,bit,invert,List.length_map]
  have h := response a (invert v)
  dsimp only at h
  rw [i] at h
  have j := (releaseOK v (trigger a)).thenRun h
  rw [←List.append_assoc] at j
  have k : Sends (lane (bit a v)) (render v (release (trigger a)))
      (rotated (lane (bit a v))) [] := j
  exact ((openLane _).join k).join (rotateLane _)

theorem eventSlots (a : Digit) : slots (event a)=5 := rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
