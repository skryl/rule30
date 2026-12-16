import Rule30.QueueVetoXnorPanel

/-! The eastern strip is the standard Uniform source itself. Only the
two designated cells in that source can vary at a fixed length. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000
open HiddenTile.Holly.Home.Sixteen (Ready code)
open TrackOrigin (literal)
open Rotor.Front.Pair.Compass.Queue (data)
open Packet (Has)

def east (m : Nat) (a b : Bool) := TrackUniform.row P (input m a b)
def install (m : Nat) (a b : Bool) : Row := fun j =>
  if j<0 then Vane.control j else if j<63 then panel.testBit j.toNat else east m a b (j-63)
def rear := data (Latch.table P) ++ [true]

theorem layout (m : Nat) (a b : Bool) :
    (literal (Latch.table P)).data (TrackUniform.pack (input m a b))=
      [true,false,true] ++ input m a b ++ rear := by
  have h : TrackUniform.pad (input m a b)=0 := by
    rw [TrackUniform.pad,width,(count m).2]
  rw [TrackUniform.layout,TrackUniform.pack,h,rear]
  simp [List.append_assoc]

theorem literalBit (m : Nat) (a b : Bool) (i : Nat) :
    east m a b i=(([true,false,true] ++ input m a b ++ rear)[i]?).getD false := by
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

theorem read (m : Nat) (a b : Bool) (k : Nat) :
    east m a b k=if k=975 then a else if k=3303 then b else east m false false k := by
  rw [literalBit,literalBit]
  by_cases e : k<3
  · simp only [List.append_assoc,List.getElem?_append_left
      (show k<[true,false,true].length from e),if_neg (show k≠975 by omega),
      if_neg (show k≠3303 by omega)]
  have l := (count m).1
  simp only [List.getElem?_append,List.length_append,width,
    show [true,false,true].length=3 from rfl,if_neg e]
  split
  · rw [input,input,
      pair_at (by decide) (by omega),pair_at (by decide) (by omega)]
    simp only [show [true,false,true].length=3 from rfl,if_pos (show k-3<total m by omega),
      Option.getD_some,show k-3=972 ↔ k=975 by omega,show k-3=3300 ↔ k=3303 by omega]
    repeat' first | rfl | split
  rw [if_neg (show k≠975 by omega),if_neg (show k≠3303 by omega)]

theorem base (m : Nat) (k : Nat) (l : k<13950) : east m false false k=(5:Nat).testBit k := by
  rw [literalBit]
  by_cases e : k<3
  · rw [List.append_assoc,List.getElem?_append_left (show k<[true,false,true].length from e)]
    exact (by decide : ∀i : Fin 3,([true,false,true][i.val]?).getD false=
      (5:Nat).testBit i.val) ⟨_,e⟩
  have f := (count m).1
  rw [List.getElem?_append_left (by rw [List.length_append,width];omega),
    List.getElem?_append_right (show [true,false,true].length≤k by simp;omega),input,
    pair_at (by decide) (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (by decide : 5<2^3) (Nat.pow_le_pow_right (by decide) (show 3≤k by omega)))]
  simp [show k-3<total m by omega]

theorem guarded (m : Nat) (a b : Bool) (k : Nat) (l : k<13950) :
    (digits a b).testBit k=east m a b k := by
  have e (p : Bool) (i : Nat) : (p.toNat <<< i).testBit k=(if k=i then p else false) := by
    cases p
    · simp
    · rw [show true.toNat <<< i=2^i by simp [Nat.shiftLeft_eq],Nat.testBit_two_pow]
      by_cases t : k=i
      · simp [t]
      simp [t,Ne.symm t]
  rw [digits,Nat.testBit_or,Nat.testBit_or,e,e,read,base m k l]
  by_cases p : k=975
  · subst k;cases a <;> cases b <;> decide
  by_cases q : k=3303
  · subst k;cases a <;> cases b <;> decide
  simp [p,q]

theorem admitted (m : Nat) (a b : Bool) : Flight (install m a b) a b := by
  have h : Has (install m a b) 0 63 panel := by
    intro k l
    rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
    rfl
  have v : Has (install m a b) (0+↑(63:Nat)) 13950 (digits a b) := by
    intro k l
    rw [install,if_neg (by omega),if_neg (by omega),guarded _ _ _ _ l]
    congr 1
    omega
  exact h.append v

theorem only (m : Nat) (a b : Bool) (j : Int) :
    install m a b j=if j=1038 then a else if j=3366 then b else install m false false j := by
  rw [install,install]
  split
  · rw [if_neg (by omega),if_neg (by omega)]
  split
  · rw [if_neg (by omega),if_neg (by omega)]
  rw [show j-63=↑(j-63).toNat by omega,read]
  simp only [show (j-63).toNat=975 ↔ j=1038 by omega,show (j-63).toNat=3303 ↔ j=3366 by omega]

theorem ready (m : Nat) (a b : Bool) : Vane.Armed (install m a b) :=
  ⟨fun _ l => if_pos l,register (admitted _ _ _)⟩

def board (m : Nat) (a b : Bool) : Cycle.Board P (input m a b) where
  x := install m a b
  R := 1048576
  d := 63
  pulse := Vane.active (ready m a b)
  short := Nat.le_trans (by decide) (Cycle.large ..)
  width := by decide
  data := by intro j l; rw [install,if_neg (by omega),if_neg (by omega)];rfl

end Rule30.QueueVeto.Xnor
