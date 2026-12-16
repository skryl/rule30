import Rule30.DrumEastDualGate
import Rule30.DrumEastConnect

/-! A single west serving all four input rows and all later Carry slots.
The only input cells are +209 and +506. -/
namespace Rule30.DrumEast.Dual
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
open DrumPitch
open DrumMirror.Rail (shift shifted)

variable (p : Carry.Policy) (n m : Nat) (a b : Bool) (tail : Row)

def stock (p : Carry.Policy) (n : Nat) (qs : List Nat) : Row :=
  fun i => code (qs++Carry.tape p n 0 (-i).toNat) i

def raw (p : Carry.Policy) (n : Nat) (qs : List Nat) (w z : Nat) (tail : Row) : Row :=
  fun i => if i<0 then stock p n qs i else if i<w then z.testBit i.toNat else tail (i-12)

def layout (p : Carry.Policy) (n m : Nat) (a b : Bool) (tail : Row) :=
  raw p n (route m) 650 (start a b) tail

def row (p : Carry.Policy) (n m : Nat) (a b : Bool) (tail : Row) :=
  shift (layout p n m a b tail) (-12)

theorem supply (qs : List Nat) (w z r : Nat) :
    Held (raw p n qs w z tail) (qs++Carry.tape p n 0 r) w z := by
  constructor
  · intro i lo hi
    let k := (-i).toNat
    have u := DrumMirror.Rail.Infinite.fixed (qs++Carry.tape p n 0 r)
      (Carry.tape p n (0+r) k) i lo hi
    have v := DrumMirror.Rail.Infinite.fixed (qs++Carry.tape p n 0 k)
      (Carry.tape p n (0+k) r) i
      (by rw [List.length_append];have e := Carry.enough p n 0 k;unfold k at *;omega) hi
    rw [List.append_assoc,← Carry.splitTape] at u v
    rw [Nat.add_comm k r] at v
    rw [raw,if_pos hi,stock]
    exact v.symm.trans u
  intro i l
  rw [raw,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem installed (r : Nat) :
    Held (layout p n m a b tail) (route m++Carry.tape p n 0 r) 650 (start a b) :=
  supply p n tail _ _ _ _

theorem inputs : row p n m a b tail 209=a ∧ row p n m a b tail 506=b :=
  selected a b

theorem only (u v : Bool) (i : Int) (h : i≠209) (k : i≠506) :
    row p n m a b tail i=row p n m u v tail i := by
  simp only [row,shift,layout,raw]
  split
  · rfl
  split
  · exact (rest _ (by omega) (by omega) a b).trans (rest _ (by omega) (by omega) u v).symm
  rfl

theorem exterior (i : Int) (h : 638≤i) : row p n m a b tail i=tail i := by
  rw [row,shift,layout,raw,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

theorem coordinates (x : Row) (k : Nat) : Carry.stage (shift x (-12)) k=frame x (3*k) := by
  funext i
  rw [Carry.stage,shifted,Recurrent.frame]
  congr 1 <;> omega

theorem receive (f : Bool) :
    Carry.Live p n 0 (Carry.stepBy (change (Carry.stage (row p n m a b tail)
      (firstBlock m)) f) 43) true (response a b f) := by
  intro r
  have e := runGate (installed p n m a b tail r) f
  have g (d : Bool) : 975945+2048*d.toNat=Carry.feed true d := by cases d <;> rfl
  rw [g] at e
  rw [row,coordinates]
  exact e

theorem live :
    Carry.Live p n 0 (Carry.stage (row p n m a b tail) (secondBlock m)) true (a || b) := by
  rw [secondBlock,Connect.stage_add]
  have e := receive p n m a b tail false
  rw [ordinary] at e
  exact e

end Rule30.DrumEast.Dual
