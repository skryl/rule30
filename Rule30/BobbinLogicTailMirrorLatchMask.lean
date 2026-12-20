import Rule30.BobbinLogicTailMirrorLatchMeter
import Rule30.BobbinLogicTailMirrorMask

/-! With an arbitrary initial value and any sequence of independently
installed commands, fixed source exhaustion recognizes all 32 Boolean
predicates of the updated register modulo five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
open HiddenTile.Ivy.Fifo (Word line)
open Release.Mask (checks haltAt)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure Policy where
  data : Tape
  steps : List Nat

def Valid (m : Fin 32) (p : Policy) : Prop :=
  ∀i : Digit, checks (turns ⟨2+i,1::p.data⟩ (p.steps[i.val]!)) (haltAt m i)
instance (m : Fin 32) (p : Policy) : Decidable (Valid m p) := by unfold Valid;infer_instance

def policy : (m : Fin 32) → {p : Policy // Valid m p}
  | 0 => ⟨⟨[1,2],[7,3,0,0,5]⟩,by decide +kernel⟩
  | 1 => ⟨⟨[2,0],[9,3,0,0,5]⟩,by decide +kernel⟩
  | 2 => ⟨⟨[0],[6,3,0,0,12]⟩,by decide +kernel⟩
  | 3 => ⟨⟨[0,0,2],[8,5,0,0,8]⟩,by decide +kernel⟩
  | 4 => ⟨⟨[3,3,1],[1,1,3,5,2]⟩,by decide +kernel⟩
  | 5 => ⟨⟨[3,4],[8,1,6,6,4]⟩,by decide +kernel⟩
  | 6 => ⟨⟨[0,3,1],[4,6,5,6,4]⟩,by decide +kernel⟩
  | 7 => ⟨⟨[1,0,2,2,3],[10,9,5,4,2]⟩,by decide +kernel⟩
  | 8 => ⟨⟨[4],[7,3,0,4,4]⟩,by decide +kernel⟩
  | 9 => ⟨⟨[4,3],[7,1,1,4,2]⟩,by decide +kernel⟩
  | 10 => ⟨⟨[2,4],[6,8,0,5,3]⟩,by decide +kernel⟩
  | 11 => ⟨⟨[3,3,1,3],[6,5,5,9,2]⟩,by decide +kernel⟩
  | 12 => ⟨⟨[3,1,3],[1,1,4,3,2]⟩,by decide +kernel⟩
  | 13 => ⟨⟨[1,0,3],[8,9,5,6,2]⟩,by decide +kernel⟩
  | 14 => ⟨⟨[1,1,0,2,3],[2,9,5,5,2]⟩,by decide +kernel⟩
  | 15 => ⟨⟨[0,2,2,3,1],[7,9,5,7,15]⟩,by decide +kernel⟩
  | 16 => ⟨⟨[3],[4,1,1,1,2]⟩,by decide +kernel⟩
  | 17 => ⟨⟨[1,3],[8,1,1,1,2]⟩,by decide +kernel⟩
  | 18 => ⟨⟨[],[11,3,0,0,2]⟩,by decide +kernel⟩
  | 19 => ⟨⟨[2,1],[7,8,0,0,3]⟩,by decide +kernel⟩
  | 20 => ⟨⟨[3,4,2],[7,1,5,4,8]⟩,by decide +kernel⟩
  | 21 => ⟨⟨[4,3,4,2],[9,1,5,4,10]⟩,by decide +kernel⟩
  | 22 => ⟨⟨[3,3,3,3],[12,4,4,1,2]⟩,by decide +kernel⟩
  | 23 => ⟨⟨[1,3,3,3,3],[8,4,4,1,2]⟩,by decide +kernel⟩
  | 24 => ⟨⟨[4,3,3],[1,1,6,3,5]⟩,by decide +kernel⟩
  | 25 => ⟨⟨[2,4,0,3,3],[6,5,3,6,6]⟩,by decide +kernel⟩
  | 26 => ⟨⟨[4,0,2],[6,5,0,4,8]⟩,by decide +kernel⟩
  | 27 => ⟨⟨[2,1,4,0,1],[23,10,0,6,5]⟩,by decide +kernel⟩
  | 28 => ⟨⟨[3,3],[1,1,3,3,2]⟩,by decide +kernel⟩
  | 29 => ⟨⟨[0,2,4,0,3,3],[8,3,11,6,7]⟩,by decide +kernel⟩
  | 30 => ⟨⟨[0,3],[4,6,5,6,4]⟩,by decide +kernel⟩
  | 31 => ⟨⟨[1,1,1,0,3],[23,10,5,6,3]⟩,by decide +kernel⟩
  | ⟨_+32,h⟩ => by omega

def program (n : Nat) (t : Word) (m : Fin 32) :=
  machine n t (policy m).val.data

theorem recognizes (n : Nat) (t : Word) (m : Fin 32) :
    (∃i,line source (program n t m) i=[]) ↔ haltAt m (phase (total n t))=true := by
  rw [program,branch,Depth.drop _ ((policy m).val.steps[(phase (total n t)).val]!)]
  exact Release.Mask.correct _ _ ((policy m).property (phase (total n t)))

theorem two (a b : Bool) :
    (∃i,line source (program 0 [a,b] 16) i=[]) ↔ (a&&b)=true := by
  rw [recognizes]
  cases a <;> cases b <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
