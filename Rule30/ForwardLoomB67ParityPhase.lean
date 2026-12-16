import Rule30.ForwardLoomB67ParityCounter

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

/-! The two prefix signals below refer to ordinary commands of the
eight-rule tape. In particular q is the bit selecting the live half at
the entry of each block in the fourth literal generation. -/

def fiber (P w : Word) := Weave.middle (w.flatMap ((machine P).route true))

theorem fiber_append (P u v : Word) : fiber P (u++v)=fiber P u ++ fiber P v := by
  simp only [fiber,Weave.middle,List.flatMap_append]

def boundary (P : Word) (m e : Nat) (w v pre : Word) :=
  Rule30.DoubleRelay.Bobbin.Weave.cost (machine P).compile (false,load m e w v) +
    8*(inside m e w v ++ [false]).length+(fiber P (code m pre)).length

def residual (m e : Nat) (w v post : Word) :=
  code m post ++ (pair v ++ (code m w ++ (Z (2*e) ++ [false])))

theorem phased (P : Word) (m e : Nat) (h : P.length=2*m) (pre post v : Word) :
    let w := pre++post
    let x := Rule30.DoubleRelay.Bobbin.Weave.start (machine P).compile (false,load m e w v)
    iterateSource CTS.next x (boundary P m e w v pre)=
      ⟨Weave.slot (!(parity pre)),
        fiber P (residual m e w v post) ++ Weave.input (leaves P m false pre)⟩ := by
  dsimp only
  rw [boundary,Code.plus,Code.plus,Rule30.DoubleRelay.Bobbin.Weave.step,
    Weave.Machine.exactly,first]
  have r := Weave.middleAt (machine P).compile
    (true,inside m e (pre++post) v ++ [false])
  dsimp only at r
  rw [r]
  have z : inside m e (pre++post) v ++ [false]=
      code m pre ++ residual m e (pre++post) v post := by
    simp only [inside,residual,code,List.flatMap_append,List.append_assoc]
  change iterateSource CTS.next
    (⟨Weave.slot true,fiber P (inside m e (pre++post) v ++ [false])⟩ :
      CTS.Config (Rule30.DoubleRelay.Bobbin.Weave.program (machine P).compile)) _=_
  rw [z,fiber_append,Code.passBy]
  have a := (channel P m h false pre).1
  rw [Bool.false_xor,Bool.not_false] at a
  have b := Weave.scanned (machine P).compile true
    ((code m pre).flatMap ((machine P).route true))
  rw [Weave.Machine.routed,a] at b
  unfold fiber
  rw [b.1,b.2]

theorem letter (P : Word) (q d : Bool) (ys : Word) :
    let c := (machine P).compile
    let x : CTS.Config (Rule30.DoubleRelay.Bobbin.Weave.program c) :=
      ⟨Weave.slot (!q),Weave.record (some d) ++ ys⟩
    iterateSource CTS.next x 8=
      ⟨Weave.slot (!q),ys++(if q then Weave.letter d else [])⟩ := by
  dsimp only
  have e := Code.passBy (p:=Rule30.DoubleRelay.Bobbin.Weave.program (machine P).compile)
    (Weave.slot (!q)) (Weave.record (some d)) ys
  rw [Weave.at_record,show (Weave.record (some d)).length=8*1 by cases d <;> rfl,
      Weave.fixed] at e
  rw [e]
  cases q <;> cases d <;> rfl

end Rule30.ForwardLoom.B67.Parity
