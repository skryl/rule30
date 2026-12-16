import Rule30.DrumEastReceive

/-! The entire west is fixed independently of the sole data bit.
The common preparation supports any subsequent Carry policy. -/
namespace Rule30.DrumEast.Connect
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
open DrumPitch
open DrumMirror.Rail (shift shifted)

variable (p : Carry.Policy) (n m : Nat) (b : Bool) (tail : Row)

def stock (p : Carry.Policy) (n m : Nat) : Row := fun i => code (script m ++ Carry.tape p n 0 (-i).toNat) i
def layout (p : Carry.Policy) (n m : Nat) (b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then stock p n m i else if i<228 then (start b).testBit i.toNat else tail (i-12)
def row (p : Carry.Policy) (n m : Nat) (b : Bool) (tail : Row) := shift (layout p n m b tail) (-12)

theorem installed (r : Nat) :
    Held (layout p n m b tail) (script m++Carry.tape p n 0 r) 228 (start b) := by
  constructor
  · intro i lo hi
    let k := (-i).toNat
    have a := DrumMirror.Rail.Infinite.fixed (script m++Carry.tape p n 0 r)
      (Carry.tape p n (0+r) k) i lo hi
    have d := DrumMirror.Rail.Infinite.fixed (script m++Carry.tape p n 0 k)
      (Carry.tape p n (0+k) r) i
      (by rw [List.length_append];have z := Carry.enough p n 0 k;unfold k at *;omega) hi
    rw [List.append_assoc,← Carry.splitTape] at a d
    rw [Nat.add_comm k r] at d
    rw [layout,if_pos hi,stock]
    exact d.symm.trans a
  intro i l
  rw [layout,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem dataSite : row p n m b tail 209=b := by
  change (start b).testBit 221=b
  exact initial b

theorem oneSite (i : Int) (h : i≠209) :
    row p n m false tail i=row p n m true tail i := by
  rw [row,shift,row,shift,layout,layout]
  split
  · rfl
  split
  · exact separate _ (by omega)
  rfl

theorem exterior (i : Int) (h : 216≤i) : row p n m b tail i=tail i := by
  rw [row,shift,layout,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem connected (f : Bool) :
    Carry.Live p n 0 (receive (layout p n m b tail) m f) true (xor b f) :=
  fun r => (transfer (installed p n m b tail r) f).2

theorem live :
    Carry.Live p n 0 (Carry.stage (row p n m b tail) (entry m)) true b := by
  have e : Carry.stage (row p n m b tail) (entry m)=frame (layout p n m b tail) (3*entry m) := by
    funext i
    rw [Carry.stage,row,shifted,Recurrent.frame]
    congr 1 <;> omega
  have a := connected p n m b tail false
  rw [free] at a
  simpa [e] using a

end Rule30.DrumEast.Connect
