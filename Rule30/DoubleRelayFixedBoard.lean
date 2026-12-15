import Rule30.DoubleRelayFixedTape
import Rule30.DoubleRelayWireBeat

/-!
One bank geometry for each input width. The original little-endian
bits supply the actual commands, including any leading zeroes.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Wire (Tape At origin horizon flow)

def data (bs : Bits) (q : Bool) := Wire.board (width bs.length) (schedule bs) q
def time (w : Nat) := Window.date (horizon (width w))
def size (w : Nat) := (Wire.site (width w) (width w)-7).toNat

theorem supply (bs : Bits) (q : Bool) :
    At (width bs.length) (data bs q) (schedule bs) q := Wire.loaded (length bs)

theorem armed (bs : Bits) (q : Bool) : Armed (data bs q) origin := by
  have h := (supply bs q).openKey.1
  rw [length] at h;exact Window.armed h

theorem cost (w : Nat) :
    ↑(size w)=Wire.site (width w) (width w)-7 ∧
    3*size w≤365*width w+456 ∧ 3*time w≤715*width w+939 := by
  have u : horizon (width w)=13*width w := rfl
  have r := Window.bounds (horizon (width w))
  have p := Window.pinLarge (horizon (width w))
  unfold size time Wire.site Window.center;omega

theorem edge (bs : Bits) (q : Bool) : Wire.East (data bs q) (8+↑(size bs.length)) := by
  have r := (supply bs q).east
  rw [length,Wire.right,Nat.sub_self,Int.natCast_zero,Int.mul_zero,Int.add_zero] at r
  rw [show 8+↑(size bs.length)=Wire.site (width bs.length) (width bs.length)+1 by
    have := (cost bs.length).1;omega]
  exact r

theorem signal (bs : Bits) (q : Bool) :
    Window.Report (data bs q) (mix (tm (value bs)) q) (time bs.length) := by
  have d := (supply bs q).report
  rw [result,length] at d;exact d

theorem rhythm (bs : Bits) (q : Bool) :
    Window.Rhythm (data bs q) (mix (tm (value bs)) q) 0 (time bs.length+1) := by
  have d := (supply bs q).beat
  rw [result,length,horizon,Nat.sub_self] at d;exact d

def high : Bits → Bits
  | [] => [false]
  | [_] => [false]
  | _::b::bs => b::bs

def gate : Bits → Bool
  | [] => false
  | q::_ => q

def seed (w : Bits) := data (high w) (gate w)
def span (w : Bits) := size (high w).length

def encoder : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := origin
  data w := List.ofFn fun i : Fin (span w) => seed w (origin+↑i.val)

theorem row (w : Bits) : encoder.row w=seed w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoder]
  split
  · rename_i h
    rw [seed,(armed _ _).1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rule30.Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin+↑(i-origin).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn,span] at h
  rw [seed,(edge _ _).far _ (by have : origin=9 := rfl;omega)]
  simp [Period.read]

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
