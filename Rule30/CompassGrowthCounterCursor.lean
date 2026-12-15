import Rule30.CompassGrowthCounterCursorBound

/-!
A countdown represented by a marker and 512 finite states. The
marker only moves right by unit steps between reloads. A reload
uses the global row reader and may place the marker at a distance.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock

structure Cursor where
  site : Int
  phase : Fin 512
  deriving DecidableEq, Repr

namespace Cursor

def mark (r : Nat) : Cursor := ⟨-↑(r/512:Nat),⟨r%512,by omega⟩⟩

def contact (a : Cursor) := decide (a.site=0 ∧ a.phase.val=0)

def slide (a : Cursor) : Cursor :=
  if a.phase.val=0 then ⟨a.site+1,511⟩
  else ⟨a.site,⟨a.phase.val-1,by have := a.phase.isLt;omega⟩⟩

def advance (s : Crop) (a : Cursor) :=
  if a.contact then mark (jump (align s)) else a.slide

def fire (s : Crop) (a : Cursor) := a.contact && alarm (align s)

def track (s : Nat → Crop) : Nat → Cursor
  | 0 => mark 1
  | t+1 => advance (s t) (track s t)

theorem mark_contact (r : Nat) : (mark r).contact=decide (r=0) := by
  apply decide_eq_decide.mpr
  simp only [mark]
  omega

theorem step (r : Nat) : (mark (r+1)).slide=mark r := by
  simp only [mark,slide]
  split
  · rename_i h
    rw [show -(↑((r+1)/512:Nat):Int)+1= -↑(r/512:Nat) by omega]
    congr 1
    apply Fin.ext
    change 511=r%512
    omega
  rw [show (r+1)/512=r/512 by omega]
  congr 1
  apply Fin.ext
  dsimp only
  omega

theorem one_tick (s : Crop) (r : Nat) : advance s (mark r)=mark (tick s r) := by
  rw [advance,mark_contact,tick]
  cases r with
  | zero => rfl
  | succ n => simp [step]

theorem follows (s : Nat → Crop) (t : Nat) : track s t=mark (remaining s 1 t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [track,ih,one_tick,remaining]

theorem local_step (s : Crop) (a : Cursor) (h : a.contact=false) :
    advance s a=a.slide ∧
      ((advance s a).site=a.site ∨ (advance s a).site=a.site+1) := by
  rw [advance,h]
  simp only [Bool.false_eq_true,if_false,true_and]
  rw [slide]
  split <;> simp

theorem same_alarm (s : Nat → Crop) (t : Nat) :
    fire (s t) (track s t)=Clock.fire s 1 t := by
  rw [fire,follows,mark_contact]
  rfl

end Cursor
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock
