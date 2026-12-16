import Rule30.TrackChimeVaneClock

namespace Rule30.TrackChime.Vane
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2500000
open Rule30.Plan.Packed (join)

/-! The payload is a digit of the literal Uniform input, with no
second copy. The control fits against its 10 header and delimiter. -/
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin.Track.Latch (Emitter)
open Rule30.DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open TrackOrigin (literal)
open Rotor.Front.Pair.Compass.Queue (data)

def w (m : Nat) (b : Bool) := input (m*3+6) b
def face (b : Bool) : Word :=
  [true,false,false,false,false,false,false,true,true,false,b]
def rear (m : Nat) := Z (length (m*3+7)-3) ++ data (Latch.table P) ++ [true]
def east (m : Nat) (b : Bool) := TrackUniform.row P (w m b)
def install (m : Nat) (b : Bool) : Row := fun j =>
  if j<0 then control j else if j<4023 then strip.testBit j.toNat else east m b (j-4023)

variable {m : Nat} {b : Bool}

theorem pad (m : Nat) (b : Bool) : TrackUniform.pad (w m b)=5 := by
  have ⟨q,r⟩ := long m
  rw [TrackUniform.pad,w,input,show m*3+6+1=m*3+7 by omega,size (by omega),r]

set_option maxRecDepth 1000

theorem layout (m : Nat) (b : Bool) :
    (literal (Latch.table P)).data (TrackUniform.pack (w m b))=face b ++ rear m := by
  rw [TrackUniform.layout,TrackUniform.pack,pad,w,input,show m*3+6+1=m*3+7 by omega,stem,rear,
    show length (m*3+7)-3=3+(length (m*3+7)-6) by have := long m;omega,Z_add]
  simp only [face,show Z 3=[false,false,false] by rfl,
    show List.replicate 5 false=[false,false,false,false,false] by rfl,
    List.append_assoc,List.cons_append,List.nil_append]

theorem literalBit (m : Nat) (b : Bool) (i : Nat) :
    east m b i=((face b ++ rear m)[i]?).getD false := by
  rw [east,TrackUniform.row,Encoding.row,←layout]
  simp only [show (literal (Latch.table P)).start _=0 by rfl,
    if_neg (show ¬(↑i:Int)<0 by omega),Int.sub_zero,show (↑i:Int).toNat=i from rfl]
  split
  · rename_i h
    simp [List.getElem?_eq_getElem h]
  rename_i h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
  exact (show ∀k,(literal (Latch.table P)).right.read k=false from fun k =>
    by simp [literal,Watched.code,Period.read]) _

theorem guarded (m : Nat) (b : Bool) (k : Nat) (l : k<9990) :
    (lead b).testBit k=east m b k := by
  rw [literalBit]
  by_cases a : k<11
  · rw [List.getElem?_append_left (show k<(face b).length from a)]
    exact (by decide +kernel : ∀p,∀j : Fin 11,(lead p).testBit j.val=
      ((face p)[j.val]?).getD false) b ⟨k,a⟩
  have q : 11≤k := by omega
  have z : lead b<2^11 := by cases b <;> decide
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) q)),
    List.getElem?_append_right (show (face b).length≤k from q),rear,List.append_assoc,
    List.getElem?_append_left (by rw [Z_length];have := long m;omega),
    Z,List.getElem?_replicate]
  split <;> rfl

theorem admitted (m : Nat) (b : Bool) : flight (install m b) b := by
  have h : Has (install m b) 0 4023 strip := by
    intro k l
    rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
    rfl
  have v : Has (install m b) (0+↑(4023:Nat)) 9990 (lead b) := by
    intro k l
    rw [install,if_neg (by omega),if_neg (by omega),guarded _ _ _ l]
    congr 1
    omega
  exact h.append v

theorem only (m : Nat) (j : Int) :
    install m false j≠install m true j ↔ j=4033 := by
  rw [install,install]
  split
  · simp;omega
  split
  · simp;omega
  rw [show j-4023=↑(j-4023).toNat by omega,literalBit,literalBit]
  by_cases l : (j-4023).toNat<11
  · rw [List.getElem?_append_left (show _<(face false).length from l),
        List.getElem?_append_left (show _<(face true).length from l)]
    exact ((by decide +kernel : ∀i : Fin 11,
      ((face false)[i.val]?).getD false≠((face true)[i.val]?).getD false ↔ i.val=10)
      ⟨_,l⟩).trans (by simp;omega)
  have r : 11≤(j-4023).toNat := by omega
  rw [List.getElem?_append_right (show (face false).length≤_ from r),
      List.getElem?_append_right (show (face true).length≤_ from r)]
  simp [face];omega

theorem ready (m : Nat) (b : Bool) : Armed (install m b) :=
  ⟨fun _ l => if_pos l,register (admitted _ _)⟩

def board (m : Nat) (b : Bool) : Cycle.Board P (w m b) where
  x := install m b
  R := 1048576
  d := 4023
  pulse := active (ready m b)
  short := Nat.le_trans (by decide) (Cycle.large ..)
  width := by decide
  data := by intro j l; rw [install,if_neg (by omega),if_neg (by omega)];rfl

end Rule30.TrackChime.Vane
