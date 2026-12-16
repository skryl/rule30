import Rule30.DrumEastRollPort
import Rule30.DrumMirrorInfinite

/-! One common infinite tape. The only variable input cells are
literal sites 209 and 219. Any number of writes is supported. -/
namespace Rule30.DrumEast.Roll
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
open Fifo (choose wide middle)

open DrumMirror.Rail (shift shifted)
open EdgeTrain (put)

def west : Row := fun i => code (Dual.prime++copies script (-i).toNat) i
def base (a b : Bool) (tail : Row) : Row := fun i =>
  if i<0 then west i else if i<650 then (Fifo.start a b).testBit i.toNat else tail (i-12)
def row (a b : Bool) (tail : Row) := shift (base a b tail) (-12)

def Live (x : Row) (a b : Bool) := ∀ k, Held x (copies script k) 640 (wide a b)
def set (x : Row) (v : Bool) := frame (put (frame x 427) 517 v) 101

theorem scriptSize : script.length=528 := by rfl

theorem length (k : Nat) : (copies script k).length=528*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,List.length_append,scriptSize,ih,Nat.mul_succ,Nat.add_comm]

theorem add (n k : Nat) : copies script (n+k)=copies script n++copies script k := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem installed (a b : Bool) (tail : Row) (r : Nat) :
    Held (base a b tail) (Dual.prime++copies script r) 650 (Fifo.start a b) := by
  constructor
  · intro i lo hi
    let k := (-i).toNat
    have u := DrumMirror.Rail.Infinite.fixed (Dual.prime++copies script r)
      (copies script k) i lo hi
    have v := DrumMirror.Rail.Infinite.fixed (Dual.prime++copies script k)
      (copies script r) i
      (by rw [List.length_append,length];unfold k;omega) hi
    rw [List.append_assoc,← add] at u v
    rw [Nat.add_comm k r] at v
    rw [base,if_pos hi,west]
    exact v.symm.trans u
  intro i l
  rw [base,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

theorem live (a b : Bool) (tail : Row) : Live (frame (base a b tail) 165) a b :=
  fun k => (installed a b tail k).pass (Dual.safeCopies 33) (Fifo.load a b)

theorem inputs (a b : Bool) (tail : Row) : row a b tail 209=a ∧ row a b tail 219=b :=
  Fifo.selected a b

theorem only (a b u v : Bool) (tail : Row) (i : Int) (h : i≠209) (k : i≠219) :
    row a b tail i=row u v tail i := by
  simp only [row,shift,base]
  split
  · rfl
  split
  · exact (Fifo.isolated a b _ (by omega) (by omega)).trans
      (Fifo.isolated u v _ (by omega) (by omega)).symm
  rfl

theorem exterior (a b : Bool) (tail : Row) (i : Int) (h : 638≤i) : row a b tail i=tail i := by
  rw [row,shift,base,if_neg (by omega),if_neg (by omega),show i- -12-12=i by omega]

variable {x : Row} {a b : Bool}

theorem Live.left (h : Live x a b) (i : Int) (hi : i<0) :
    x i=code (copies script (-i).toNat) i :=
  (h (-i).toNat).tape i (by rw [length];omega) hi

theorem Live.first (h : Live x a b) :
    Packet.Has (frame x 45) 0 20 (975945+2048*a.toNat) := by
  have u : Held x (script++[]) 640 (wide a b) := h 1
  rw [script,List.append_assoc] at u
  exact issue u

theorem Live.pin (h : Live x a b) : frame x 45 11=a :=
  ((h.first 11 (by decide)).symm.trans (by cases a <;> rfl))

theorem Live.port (h : Live x a b) : frame x 427 517=a :=
  read (ys:=[]) (h 1)

theorem Live.next (h : Live x a b) : Live (frame x 528) b a :=
  fun k => step (ys:=copies script k) (h (k+1))

theorem Live.write (h : Live x a b) (v : Bool) : Live (set x v) b v :=
  fun k => Roll.write (ys:=copies script k) (h (k+1)) v

theorem Live.pairs (h : Live x a b) (k : Nat) : Live (frame x (1056*k)) a b := by
  induction k with
  | zero => rw [Nat.mul_zero,frame_zero];exact h
  | succ k ih =>
    rw [Nat.mul_succ,frame_add,show (1056:Nat)=528+528 by rfl,frame_add]
    exact ih.next.next

end Rule30.DrumEast.Roll
