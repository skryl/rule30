import Rule30.DrumPitchLogicArc

/-! A finite transition table verified against the underlying 39-tick circuits. The table index determines all three commands, independently of the current data. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev Key := Fin 76
abbrev Op := Fin 18
abbrev Label := Fin 5
abbrev Ops := List Op

def selectCase {α : Type} (a : Idx → α) (b : Extra → α) (k : Key) : α :=
  if h : k.val<60 then a ⟨k.val,h⟩ else b ⟨k.val-60,by omega⟩

def sample := selectCase Socket.spec spec
def strip := selectCase Socket.seq seq
def first := selectCase Socket.pinVal pinVal
def last := selectCase Socket.beamVal beamVal
def word (s : Label) := [320585,975945,107593,205897,730185][s.val]!
def cmd (q : Op) := [
  [152106, 473004, 153202],
  [153035, 421434, 153202],
  [152899, 494063, 153202],
  [154672, 126345, 153202],
  [154431, 219270, 153202],
  [152939, 448445, 153202],
  [152943, 27464, 153202],
  [152899, 358672, 153202],
  [154628, 168368, 153202],
  [152950, 382448, 153202],
  [152896, 425083, 153202],
  [152920, 139966, 153202],
  [152899, 219270, 153202],
  [154683, 41298, 153202],
  [152898, 179793, 153202],
  [154634, 179793, 153202],
  [153003, 493719, 153202],
  [152904, 350262, 153202]][q.val]!

structure Link where
  ok : Bool
  key : Key
  next : Label
  pin : Bool
  lamp : Bool
deriving Inhabited

def link (q : Op) (s : Label) : Link := [
  [⟨true,0,4,false,true⟩, ⟨false,0,0,false,false⟩, ⟨true,10,2,true,false⟩, ⟨true,15,3,true,true⟩, ⟨true,5,0,false,true⟩],
  [⟨true,6,3,false,false⟩, ⟨false,0,0,false,false⟩, ⟨true,11,1,false,true⟩, ⟨true,16,2,false,false⟩, ⟨true,1,4,false,true⟩],
  [⟨true,60,4,false,false⟩, ⟨true,12,2,false,false⟩, ⟨true,17,4,false,false⟩, ⟨true,7,3,false,false⟩, ⟨true,2,1,false,false⟩],
  [⟨false,0,0,false,false⟩, ⟨true,3,3,false,false⟩, ⟨true,13,4,false,false⟩, ⟨true,8,1,false,false⟩, ⟨true,18,0,false,true⟩],
  [⟨true,19,1,false,true⟩, ⟨true,9,2,false,false⟩, ⟨false,0,0,false,false⟩, ⟨true,4,4,false,false⟩, ⟨true,14,0,false,true⟩],
  [⟨true,28,4,false,true⟩, ⟨true,32,3,false,true⟩, ⟨true,24,2,false,true⟩, ⟨false,0,0,false,false⟩, ⟨true,20,0,false,true⟩],
  [⟨true,21,2,false,true⟩, ⟨false,0,0,false,false⟩, ⟨true,25,0,false,false⟩, ⟨true,33,4,false,true⟩, ⟨true,29,1,false,false⟩],
  [⟨true,26,3,false,false⟩, ⟨true,30,4,false,false⟩, ⟨true,22,2,false,false⟩, ⟨false,0,0,false,false⟩, ⟨true,34,0,false,false⟩],
  [⟨true,35,0,false,false⟩, ⟨true,65,3,false,true⟩, ⟨true,23,3,false,true⟩, ⟨true,27,1,false,false⟩, ⟨true,31,4,false,false⟩],
  [⟨true,40,1,false,true⟩, ⟨true,38,0,false,true⟩, ⟨true,36,2,false,false⟩, ⟨false,0,0,false,false⟩, ⟨true,42,3,false,false⟩],
  [⟨true,39,0,false,false⟩, ⟨true,41,1,false,false⟩, ⟨true,37,3,false,false⟩, ⟨true,43,4,false,false⟩, ⟨true,70,0,false,true⟩],
  [⟨true,48,4,false,false⟩, ⟨true,46,3,false,true⟩, ⟨true,44,1,false,true⟩, ⟨true,71,1,false,true⟩, ⟨true,50,0,false,false⟩],
  [⟨true,51,4,false,false⟩, ⟨true,45,3,false,false⟩, ⟨false,0,0,false,false⟩, ⟨true,47,1,false,false⟩, ⟨true,49,0,false,false⟩],
  [⟨false,0,0,false,false⟩, ⟨true,54,2,false,true⟩, ⟨true,53,1,false,false⟩, ⟨true,52,4,false,false⟩, ⟨true,55,0,false,true⟩],
  [⟨true,59,2,false,true⟩, ⟨true,58,1,false,true⟩, ⟨true,57,4,false,true⟩, ⟨true,56,3,false,true⟩, ⟨false,0,0,false,false⟩],
  [⟨true,62,4,false,true⟩, ⟨false,0,0,false,false⟩, ⟨true,63,3,false,true⟩, ⟨true,64,2,false,true⟩, ⟨true,61,0,false,false⟩],
  [⟨true,66,2,false,false⟩, ⟨true,69,3,false,false⟩, ⟨false,0,0,false,false⟩, ⟨true,68,1,false,true⟩, ⟨true,67,4,false,false⟩],
  [⟨true,75,3,false,true⟩, ⟨true,72,0,false,false⟩, ⟨false,0,0,false,false⟩, ⟨true,74,2,false,false⟩, ⟨true,73,4,false,false⟩]][q.val]![s.val]!

theorem confirm : ∀q s,(link q s).ok=true →
    cmd q=strip (link q s).key ∧
    word s=(sample (link q s).key).input ∧
    word (link q s).next=(sample (link q s).key).output ∧
    (link q s).pin=first (link q s).key ∧
    (link q s).lamp=last (link q s).key := by decide +kernel

theorem size : ∀q,(cmd q).length=3 := by decide +kernel

variable {x : Row} {ys : List Nat} {s : Label} {q : Op}

theorem bridge (k : Key) (h : Held x (strip k++ys) 20 (sample k).input) :
    Held (stepBy x 1) ys 20 (sample k).output ∧ film x (-1)=first k ∧ read (film x)=last k := by
  unfold strip sample first last selectCase at *
  split at h
  · rename_i l
    rw [dif_pos l,dif_pos l,dif_pos l]
    exact ⟨Socket.nextBlock h,Socket.contacts h⟩
  rename_i l
  rw [dif_neg l,dif_neg l,dif_neg l]
  exact ⟨nextBlock h,contacts h⟩

theorem arc (h : Held x (cmd q++ys) 20 (word s)) (l : (link q s).ok=true) :
    Held (stepBy x 1) ys 20 (word (link q s).next) ∧
      film x (-1)=(link q s).pin ∧ read (film x)=(link q s).lamp := by
  obtain ⟨a,b,c,d,e⟩ := confirm q s l
  rw [a,b] at h
  rw [c,d,e]
  exact bridge _ h

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
