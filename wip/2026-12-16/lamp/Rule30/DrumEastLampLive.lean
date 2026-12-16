import Rule30.DrumEastLampCycle
import Rule30.DrumMirrorInfinite

/-! One common infinite tape. The only variable input cells are
literal sites 209 and 219. Any number of writes is supported. -/
namespace Rule30.DrumEast.Lamp
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
open Roll (plain safePlain)

open DrumMirror.Rail (shift shifted)
open EdgeTrain (put)

def west : Row := fun i => code (plain 225++copies script (-i).toNat) i
def base (a b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west i else if i<710 then (start a b).testBit i.toNat else tail (i-12)
def row (a b : Bool) (tail : Row) := shift (base a b tail) (-12)

def Live (x : Row) (a b : Bool) := ∀ k, Held x (copies script k) 690 (wide a b)



theorem copiesLength (k : Nat) : (copies script k).length=660*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,List.length_append,length,ih,Nat.mul_succ,Nat.add_comm]

theorem add (n k : Nat) : copies script (n+k)=copies script n++copies script k := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem installed (a b : Bool) (tail : Row) (r : Nat) :
    Held (base a b tail) (plain 225++copies script r) 710 (start a b) := by
  constructor
  · intro i lo hi
    let k := (-i).toNat
    have u := DrumMirror.Rail.Infinite.fixed (plain 225++copies script r)
      (copies script k) i lo hi
    have v := DrumMirror.Rail.Infinite.fixed (plain 225++copies script k)
      (copies script r) i
      (by rw [List.length_append,copiesLength];unfold k;omega) hi
    rw [List.append_assoc,← add] at u v
    rw [Nat.add_comm k r] at v
    rw [base,if_pos hi,west]
    exact v.symm.trans u
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem live (a b : Bool) (tail : Row) : Live (frame (base a b tail) 225) a b :=
  fun k => (installed a b tail k).pass (safePlain 225) (loaded a b)

theorem inputs (a b : Bool) (tail : Row) : row a b tail 209=a ∧ row a b tail 219=b :=
  selected a b

theorem only (a b u v : Bool) (tail : Row) (i : Int) (h : i≠209) (k : i≠219) :
    row a b tail i=row u v tail i := by
  simp only [row,shift,base]
  split
  · rfl
  split
  · exact (isolated a b _ (by omega) (by omega)).trans
      (isolated u v _ (by omega) (by omega)).symm
  rfl

theorem exterior (a b : Bool) (tail : Row) (i : Int) (h : 698≤i) : row a b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

variable {x : Row} {a b : Bool}

theorem Live.left (h : Live x a b) (i : Int) (hi : i<0) :
    x i=code (copies script (-i).toNat) i :=
  (h (-i).toNat).tape i (by rw [copiesLength];omega) hi

theorem Live.first (h : Live x a b) :
    Packet.Has (frame x 45) 0 20 (975945+2048*a.toNat) := by
  have u : Held x (script++[]) 690 (wide a b) := h 1
  rw [script,List.append_assoc] at u
  exact Lamp.first u

theorem Live.pin (h : Live x a b) : frame x 45 11=a :=
  ((h.first 11 (by decide)).symm.trans (by cases a <;> rfl))

theorem Live.emit (h : Live x a b) : run (frame x 51) 8 11=a :=
  (activity (ys:=[]) (h 1) false).1

theorem Live.port (h : Live x a b) (f : Bool) : contact x f 517=xor a f :=
  (cycle (ys:=[]) (h 1) f).1

theorem Live.transfer (h : Live x a b) (f : Bool) : Live (next x f) b (xor a f) :=
  fun k => (cycle (ys:=copies script k) (h (k+1)) f).2

theorem Live.advance (h : Live x a b) : Live (frame x 660) b a := by
  have e := h.transfer false
  rw [automatic,Bool.xor_false] at e
  exact e

theorem Live.write (h : Live x a b) (f v : Bool) : Live (replace x f v) b v :=
  fun k => overwrite (ys:=copies script k) (h (k+1)) f v

theorem Live.pairs (h : Live x a b) (k : Nat) : Live (frame x (1320*k)) a b := by
  induction k with
  | zero => rw [Nat.mul_zero,frame_zero];exact h
  | succ k ih =>
    rw [Nat.mul_succ,frame_add,show (1320:Nat)=660+660 by rfl,frame_add]
    exact ih.advance.advance

end Rule30.DrumEast.Lamp

