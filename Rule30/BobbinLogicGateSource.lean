import Rule30.BobbinLogicGateBasis

/-! A direct binary installation. The last nine bits have a fixed
carrier and two individually editable input slots. At the fourth
sweep the last high has the requested phase. Its actual appendant
ends the raw binary queue on the following sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gate
open HiddenTile.Ivy.Fifo (line Word)
open Action (below)
set_option Elab.async false

def slot (r : Digit) : Word := [r==0,r==1,r==2,r==3,r==4]

def tail (a b : Bool) : Word := [false,false,true,false,false,false,b,false,a]

def tape (w : Tape) (a b : Bool) := w.flatMap slot ++ tail a b

theorem slot.scanAt (r : Digit) : scan 0 (slot r)=⟨0,[r]⟩ := by decide +revert +kernel

theorem tail.scanAt (a b : Bool) : scan 0 (tail a b)=⟨4,data a b⟩ := by decide +revert +kernel

theorem install (w : Tape) (a b : Bool) : scan 0 (tape w a b)=⟨4,w++data a b⟩ := by
  induction w with
  | nil => exact tail.scanAt a b
  | cons r w ih =>
    rw [show tape (r::w) a b=slot r++tape w a b by simp [tape],scan.append,slot.scanAt]
    change pre [r] (scan 0 (tape w a b))=_
    rw [ih];rfl

theorem size (w : Tape) (a b : Bool) : (tape w a b).length=5*w.length+9 := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [show tape (r::w) a b=slot r++tape w a b by simp [tape],List.length_append,
      show (slot r).length=5 by rfl,ih,List.length_cons]
    omega

theorem literal {w : Tape} {f : Goal} (h : Drives w f) (a b : Bool) :
    let x := tape w a b
    let v := below w (path a b)
    read x (stamp x 4)=⟨endAt b (f a b),v++[f a b]⟩ ∧
    line source x (stamp x 5)=children v++birth (f a b) := by
  have e : read (tape w a b) (stamp (tape w a b) 4) =
      ⟨endAt b (f a b),below w (path a b)++[f a b]⟩ := by
    rw [Fifo.exact,install,writeback h]
  refine ⟨e,?_⟩
  dsimp only
  rw [show 5=4+1 by rfl,stamp,produced,e]
  simp [children]

theorem bounded (f : Goal) (a b : Bool) :
    let x := tape (program f) a b
    let v := below (program f) (path a b)
    x.length≤579 ∧
    read x (stamp x 4)=⟨endAt b (f a b),v++[f a b]⟩ ∧
    line source x (stamp x 5)=children v++birth (f a b) := by
  refine ⟨?_,literal (program.correct f) a b⟩
  dsimp only
  rw [size]
  have l := program.length f
  omega

def nand (a b : Bool) : Digit := if a && b then 0 else 1
def small : Tape := [0,0,2,2,3,3,1,1,4,4,0]

theorem small.correct : Drives small nand := by
  unfold Drives
  decide +kernel

theorem nandTape (a b : Bool) :
    let x := tape small a b
    x.length=64 ∧ ∃v,read x (stamp x 4)=⟨endAt b (nand a b),v++[nand a b]⟩ ∧
      line source x (stamp x 5)=children v++birth (nand a b) :=
  ⟨rfl,_,literal small.correct a b⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Gate
