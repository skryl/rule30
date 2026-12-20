import Rule30.BobbinLogicReturnCutAddress
import Rule30.BobbinLogicEnergyResult

/-! Convert the selected phase into the final high of the third
sweep. That high chooses the last binary appendant on sweep four. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
open Action (act below)
open Normal (move)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def taps : Tape := [0,0,0,0,1,0,1,1,1,1]
def probe := Ages.Fold.spell 0 taps
def penultimate (a q : Digit) := (Exact.sendFast q (move a taps)).ones
def finalRow (a q : Digit) := (Exact.sendFast 0 (penultimate a q)).ones
def tag (a q : Digit) := (finalRow a q).getLastD 0

theorem output (a q : Digit) :
    (Exact.sendFast q (move a taps)).write=q ∧
    (finalRow a q).dropLast ++ [tag a q] = finalRow a q := by
  decide +revert +kernel

theorem firstProbe (a : Digit) : send a probe=⟨a,move a taps⟩ := by
  have h : send 0 probe=⟨0,taps⟩ := Ages.Fold.spells _ _
  rw [Ages.Fold.translate,Ages.Fold.root,Ages.Fold.image,h]
  change State.mk (a+0) (move a taps)=_
  rw [show ∀a : Digit,a+0=a by decide]

theorem headProbe (a q z : Digit) :
    0::act probe [a,q,z]=(trace a q)++[(send z (penultimate a q)).write] := by
  have e := (output a q).1
  rw [Exact.sendFast.eq] at e
  rw [act,firstProbe,act,act,act,penultimate,Exact.sendFast.eq]
  change [0,a,(send q (move a taps)).write,_]=_
  rw [e];rfl

theorem tailProbe (a q z : Digit) :
    below probe [a,q,z]=move z (finalRow a q).dropLast ++ [z+tag a q] := by
  have h : below probe [a,q,z]=move z (finalRow a q) := by
    rw [below,firstProbe,below,below,below]
    change (send z (send q (move a taps)).ones).ones=_
    rw [finalRow,penultimate,Exact.sendFast.eq,Exact.sendFast.eq]
    exact Normal.uniform _ _
  rw [h,←(output a q).2]
  simp [move]

def input (f : Table) (N : Nat) := compiled f N ++ probe

theorem tagged (n : Nat) (a q : Digit) (f : Table) :
    ∃w,(turns ⟨0,input f (width n a (digit a q))⟩ 3).ones =
      w ++ [base a q + complete (f a) q + tag a q] := by
  have k := Scale.joined (route n a q f)
    (headProbe a q (base a q+complete (f a) q))
  rw [tailProbe] at k
  have e := congrArg State.ones k
  rw [←List.append_assoc] at e
  exact ⟨_,e⟩

def binary (f : Table) (N : Nat) : Word := Energy.literal 0 (input f N)

theorem raw (n : Nat) (a q : Digit) (f : Table) :
    let s := binary f (width n a (digit a q))
    ∃w,HiddenTile.Ivy.Fifo.line source s (stamp s 4)=
      w ++ birth (base a q + complete (f a) q + tag a q) := by
  dsimp only
  obtain ⟨v,h⟩ := tagged n a q f
  rw [stamp,produced,Fifo.exact,binary,Energy.install,h,children,List.flatMap_append]
  refine ⟨v.flatMap birth,?_⟩
  simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
