import Rule30.BobbinLogicTailMirrorMask
import Rule30.BobbinLogicTailMirrorRaceProgram

/-! A truth table selected only by the markers. The two dates are
set by separate binary inputs, and the memory on their coincidence
is the grown unary age in front of every marker. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
open HiddenTile.Ivy.Fifo (line)
open Mask (checks haltAt)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Valid (m : Fin 32) (r : Mask.Row) : Prop :=
  r.data≠[] ∧ (∀d∈r.data,West d) ∧ ∀i : Digit,
    checks (turns (output (watch i.val 1 r.data)) (r.steps[i.val]!)) (haltAt m i)
instance (m : Fin 32) (r : Mask.Row) : Decidable (Valid m r) := by unfold Valid;infer_instance

def row : (m : Fin 32) → {r : Mask.Row // Valid m r}
  | 0 => ⟨⟨[0,0],[1,11,0,3,7]⟩,by decide +kernel⟩
  | 1 => ⟨⟨[0],[2,5,16,4,0]⟩,by decide +kernel⟩
  | 2 => ⟨⟨[0,2,0,0,2],[5,13,11,4,3]⟩,by decide +kernel⟩
  | 3 => ⟨⟨[0,0,2,2,0,0],[4,12,12,5,5]⟩,by decide +kernel⟩
  | 4 => ⟨⟨[2,2,0,0,0],[1,5,7,1,3]⟩,by decide +kernel⟩
  | 5 => ⟨⟨[2,2,2,2,0],[5,5,23,9,6]⟩,by decide +kernel⟩
  | 6 => ⟨⟨[0,2,0,0,0],[3,15,8,1,3]⟩,by decide +kernel⟩
  | 7 => ⟨⟨[2,0,0,2,0,0,0,0],[5,7,18,9,1]⟩,by decide +kernel⟩
  | 8 => ⟨⟨[2,0,2,0,0],[1,1,3,9,8]⟩,by decide +kernel⟩
  | 9 => ⟨⟨[2],[7,1,9,5,0]⟩,by decide +kernel⟩
  | 10 => ⟨⟨[2,2,2,2,2,2,0,2,0,0],[1,6,8,16,2]⟩,by decide +kernel⟩
  | 11 => ⟨⟨[0,0,0,0,2],[4,10,3,10,13]⟩,by decide +kernel⟩
  | 12 => ⟨⟨[2,2,2,0,0],[1,6,9,9,3]⟩,by decide +kernel⟩
  | 13 => ⟨⟨[2,2,2,0,2],[8,9,9,5,5]⟩,by decide +kernel⟩
  | 14 => ⟨⟨[2,2,0,2,0],[1,16,7,15,1]⟩,by decide +kernel⟩
  | 15 => ⟨⟨[2,2,2,2,2,2,0,2,0,0,0,2,2],[10,20,13,32,1]⟩,by decide +kernel⟩
  | 16 => ⟨⟨[0,2,2,0],[1,0,5,6,14]⟩,by decide +kernel⟩
  | 17 => ⟨⟨[2,2,0,2,2,0,0,0],[10,11,7,7,15]⟩,by decide +kernel⟩
  | 18 => ⟨⟨[0,2,2,2,0],[1,7,1,13,18]⟩,by decide +kernel⟩
  | 19 => ⟨⟨[2,2,0,0,2,0,2,0,0,0],[8,14,2,4,17]⟩,by decide +kernel⟩
  | 20 => ⟨⟨[0,2,0,0],[1,0,11,4,18]⟩,by decide +kernel⟩
  | 21 => ⟨⟨[2,2,0],[5,5,13,6,19]⟩,by decide +kernel⟩
  | 22 => ⟨⟨[0,0,0,0,2,2,2,0,0,0],[1,28,17,10,18]⟩,by decide +kernel⟩
  | 23 => ⟨⟨[2,2,0,0,0,0,0,2,2,2,0,0,0,0],[3,17,12,28,21]⟩,by decide +kernel⟩
  | 24 => ⟨⟨[0,2,2,0,0],[1,10,8,9,8]⟩,by decide +kernel⟩
  | 25 => ⟨⟨[2,0,2,0,0,0],[4,11,18,20,12]⟩,by decide +kernel⟩
  | 26 => ⟨⟨[2,0,0,0],[1,6,30,13,13]⟩,by decide +kernel⟩
  | 27 => ⟨⟨[2,2,2,0],[5,10,5,10,13]⟩,by decide +kernel⟩
  | 28 => ⟨⟨[0,0,0,0,0,0,2,2,0,0,0],[3,14,16,16,16]⟩,by decide +kernel⟩
  | 29 => ⟨⟨[0,0,0,0],[3,0,11,48,10]⟩,by decide +kernel⟩
  | 30 => ⟨⟨[2,0,2,2,0,0,0,2,0,0,0,2,0,0],[10,25,14,23,15]⟩,by decide +kernel⟩
  | 31 => ⟨⟨[2,2,2,2,0,0,0,0,2,2,0],[14,15,19,32,30]⟩,by decide +kernel⟩
  | ⟨_+32,h⟩ => by omega

def markers (m : Fin 32) := (row m).val.data

theorem test (m : Fin 32) (n : Nat) :
    drains (output (watch n 1 (markers m))) ↔ haltAt m (phase n)=true := by
  rw [Mask.normalize,Depth.drop _ ((row m).val.steps[(phase n).val]!)]
  exact Mask.correct _ _ ((row m).property.2.2 (phase n))

theorem masked (m : Fin 32) (x y : Nat) :
    (∃t,line source (markBits (markers m)++signalA x++signalB y) t=[]) ↔
      x=y ∧ haltAt m (phase (x+1))=true := by
  obtain ⟨e,h,_⟩ := (row m).property
  rw [Fifo.halt,separate]
  by_cases g : x=y
  · subst y
    rw [Depth.drop _ (3*(x+1)+2),readout (w:=markers m) h]
    exact (test m (x+1)).trans (by simp)
  exact iff_of_false (unequal h e x y g) (fun u => g u.1)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
