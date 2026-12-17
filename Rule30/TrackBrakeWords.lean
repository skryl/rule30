import Rule30.TrackBrakeArray

/-! The two data banks are sampled at every original slot, with the
same coordinates on each sweep. Inactive slots contain literal zeros.
-/
namespace Rule30.TrackBrake
open HiddenTile.Ivy.Fifo (Word)
open TrackKiln (X Y)
set_option Elab.async false
set_option maxHeartbeats 1500000

def left (x : Row) (d i t : Nat) :=
  (List.range 8).map fun r => (watch x (place d i (r+2)) t).2.1
def right (x : Row) (d i t : Nat) :=
  (List.range 12).map fun r => (watch x (place d i r) t).2.2
def input (x : Row) (d i : Nat) :=
  (List.range 8).map fun r => x (place d i (r+2))

def blank (n : Nat) := List.replicate n false

theorem base (a : Bool) :
    (List.range 8).map (fun r => raw a (r+2))=X a ∧
    (List.range 12).map (fun r => raw a r)=Y a := by
  decide +revert +kernel

variable {d i r k : Nat} {w : Word} {a : Bool}

theorem installed (e : w[i]?=some a) : input (load d w) d i=X a := by
  rw [input,←(base a).1]
  apply List.map_congr_left
  intro r l
  exact initial e (by simp only [List.mem_range] at l;omega)

theorem data (e : w[i]?=some a) (u : r<12) (q : k≤2*d+2) :
    watch (load d w) (place d i r) (clock k) =
      record (pulse (raw a r) (depth (d+1) i) k) (phase k) :=
  (slot e u).observe (by unfold stop clock;omega)

theorem intervention (e : w[i]?=some a) (q : k<2*d+2)
    (u : k+1≤2*depth (d+1) i+1) :
    let x := load d w
    let z := place d i (2+a.toNat)
    watch x z (clock k)=record true (phase k) ∧
    watch x z (clock (k+1))=record true (phase (k+1)) ∧
    watch (cut (run x (clock k)) (z-clock k)) (z-clock k) 84=(false,false,false) := by
  have g := slot (d:=d) (r:=2+a.toNat) e (by cases a <;> decide)
  rw [show raw a (2+a.toNat)=true by simp [raw]] at g
  exact g.intervention (by unfold stop clock;omega) u

theorem both (e : w[i]?=some a) (h : k≤2*d+2) :
    let x := load d w
    let live := k≤2*depth (d+1) i+1
    left x d i (clock k)=(if live ∧ phase k=false then X a else blank 8) ∧
    right x d i (clock k)=(if live ∧ phase k=true then Y a else blank 12) := by
  dsimp only [left,right]
  constructor
  · split
    · rename_i g
      rw [←(base a).1]
      apply List.map_congr_left
      intro r l
      rw [data e (by simp only [List.mem_range] at l;omega) h]
      simp [record,pulse,g]
    · rename_i g
      unfold blank
      apply List.ext_getElem
      · simp
      intro r l v
      rw [List.getElem_map,List.getElem_range,List.getElem_replicate,
        data e (by simp at l;omega) h]
      by_cases f : phase k=false
      · simp [record,pulse,f,show ¬ k≤2*depth (d+1) i+1 from fun a => g ⟨a,f⟩]
      simp [record,f]
  · split
    · rename_i g
      rw [←(base a).2]
      apply List.map_congr_left
      intro r l
      rw [data e (List.mem_range.mp l) h]
      simp [record,pulse,g]
    · rename_i g
      unfold blank
      apply List.ext_getElem
      · simp [blank]
      intro r l v
      rw [List.getElem_map,List.getElem_range,List.getElem_replicate,
        data e (by simpa using l) h]
      by_cases f : phase k=true
      · simp [record,pulse,f,show ¬ k≤2*depth (d+1) i+1 from fun a => g ⟨a,f⟩]
      simp [record,f]

end Rule30.TrackBrake
