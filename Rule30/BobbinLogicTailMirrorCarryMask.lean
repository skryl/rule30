import Rule30.BobbinLogicTailMirrorCarryWeight
import Rule30.BobbinLogicTailMirrorMask

/-! All 32 predicates of the weighted output residue. The last
word works for both possible low digits without observing either
the trajectory or the branch in advance. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Drive
open HiddenTile.Ivy.Fifo (line)
open Release.Mask (checks haltAt)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

structure Test where
  data : Tape
  steps : List Nat

def Valid (m : Fin 32) (t : Test) : Prop :=
  ∀b : Bool, ∀i : Digit, checks
    (turns (dispatch i b t.data) (t.steps[5*b.toNat+i.val]!)) (haltAt m i)
instance (m : Fin 32) (t : Test) : Decidable (Valid m t) := by unfold Valid;infer_instance

def policy : (m : Fin 32) → {t : Test // Valid m t}
  | 0 => ⟨⟨[2,4,3,1],[3,2,1,1,3,2,2,1,1,3]⟩,by decide +kernel⟩
  | 1 => ⟨⟨[1,1,1,1,0,0,1,1],[4,3,3,0,0,3,3,3,0,0]⟩,by decide +kernel⟩
  | 2 => ⟨⟨[3,3,3,3,0,1,2,1],[1,3,3,2,1,4,6,3,2,1]⟩,by decide +kernel⟩
  | 3 => ⟨⟨[0,2,2,2],[4,3,2,0,0,7,6,3,0,0]⟩,by decide +kernel⟩
  | 4 => ⟨⟨[1,1,1,0,0],[2,3,3,0,0,2,3,3,0,0]⟩,by decide +kernel⟩
  | 5 => ⟨⟨[1,1,0,0,1,1,1,1],[5,3,5,0,0,5,3,4,0,0]⟩,by decide +kernel⟩
  | 6 => ⟨⟨[3,3,3,3,0,1,2,2],[1,3,6,2,1,4,6,7,2,1]⟩,by decide +kernel⟩
  | 7 => ⟨⟨[0,3,3,0,0,3,2,2],[4,8,4,2,3,4,11,7,2,3]⟩,by decide +kernel⟩
  | 8 => ⟨⟨[3,3,0,1],[2,1,1,3,5,2,1,1,3,3]⟩,by decide +kernel⟩
  | 9 => ⟨⟨[4,3,3,0,0],[5,1,1,4,3,4,1,1,7,9]⟩,by decide +kernel⟩
  | 10 => ⟨⟨[3,3,3,3,0,3,4,3],[4,6,1,4,5,3,7,1,5,4]⟩,by decide +kernel⟩
  | 11 => ⟨⟨[3,0,4,0,3,0,3],[7,10,3,7,2,16,8,7,8,2]⟩,by decide +kernel⟩
  | 12 => ⟨⟨[3,1,1,1,0,3],[6,5,5,6,2,2,5,6,7,3]⟩,by decide +kernel⟩
  | 13 => ⟨⟨[3,3,0,0,0,3,3],[2,3,4,4,1,2,8,4,4,1]⟩,by decide +kernel⟩
  | 14 => ⟨⟨[3,3,3,3,0,0,0,1],[1,3,6,4,1,4,6,6,5,1]⟩,by decide +kernel⟩
  | 15 => ⟨⟨[3,3,3,3,0,0,4,2],[11,8,6,6,1,19,17,17,6,1]⟩,by decide +kernel⟩
  | 16 => ⟨⟨[4,2,2],[3,2,3,0,4,4,2,3,0,4]⟩,by decide +kernel⟩
  | 17 => ⟨⟨[3,2,2,2,0,2],[4,2,1,1,5,4,2,1,1,5]⟩,by decide +kernel⟩
  | 18 => ⟨⟨[3,1,1,2,1,1],[6,6,1,1,6,2,8,1,1,8]⟩,by decide +kernel⟩
  | 19 => ⟨⟨[3,0,2,2,0,2,2,0],[5,7,1,1,10,10,10,1,1,10]⟩,by decide +kernel⟩
  | 20 => ⟨⟨[1,1,1,1,0,3,3,0],[5,1,5,6,5,2,1,5,6,4]⟩,by decide +kernel⟩
  | 21 => ⟨⟨[1,1,1,0,0,3,3,0],[3,1,5,5,5,9,1,5,4,5]⟩,by decide +kernel⟩
  | 22 => ⟨⟨[0,2,0,3,0,1,1,1],[3,6,7,5,6,12,7,12,5,6]⟩,by decide +kernel⟩
  | 23 => ⟨⟨[3,3,3,1,0,3,2,2,2],[17,6,5,17,6,6,16,7,12,7]⟩,by decide +kernel⟩
  | 24 => ⟨⟨[3,3,2,2,2,2,2,0],[2,1,1,5,3,2,1,1,4,3]⟩,by decide +kernel⟩
  | 25 => ⟨⟨[3,3,0],[2,1,1,3,3,2,1,1,3,3]⟩,by decide +kernel⟩
  | 26 => ⟨⟨[3,1,2,1,4,4,1,0],[7,8,1,10,7,2,9,1,8,7]⟩,by decide +kernel⟩
  | 27 => ⟨⟨[1,0,0,4,2,4,3,3],[15,12,11,9,8,10,13,6,12,8]⟩,by decide +kernel⟩
  | 28 => ⟨⟨[4,3,0,0,3,1,2,2],[2,4,11,7,5,10,10,10,6,8]⟩,by decide +kernel⟩
  | 29 => ⟨⟨[1,0,3,3,0,1,2],[7,1,11,6,7,10,1,16,5,11]⟩,by decide +kernel⟩
  | 30 => ⟨⟨[4,3,3,1,0,0,0,3,3,0],[6,22,11,7,10,6,12,15,7,10]⟩,by decide +kernel⟩
  | 31 => ⟨⟨[3,4,1,0,3,3,1,3,3,1,4,3,1,3,3,1,3,3,3,3],[15,33,8,11,7,15,13,8,26,19]⟩,by decide +kernel⟩
  | ⟨_+32,h⟩ => by omega

def program (r : Bank) (t : List Op) (k : Nat) (m : Fin 32) :=
  sourceWord r t k (policy m).val.data

theorem recognizes (r : Bank) (t : List Op) (k : Nat) (m : Fin 32) :
    (∃i,line source (program r t k m) i=[]) ↔
      haltAt m (phase (count (execute r t) (k+1)))=true := by
  let b := (execute r t).low
  let a := phase (count (execute r t) (k+1))
  unfold program
  refine (branch r t k _).trans ?_
  rw [Depth.drop _ ((policy m).val.steps[5*b.toNat+a.val]!)]
  exact Release.Mask.correct _ _ ((policy m).property b a)

/-- The old bit supplies the first contribution and the new one controls
two later writes. Their contributions occupy four different residues. -/
theorem twoBits (a b : Bool) :
    phase (count (execute ⟨0,a⟩ [.load b]) 2)=phase (2+a.toNat+2*b.toNat) := by
  cases a <;> cases b <;> rfl

theorem both (a b : Bool) :
    (∃i,line source (program ⟨0,a⟩ [.load b] 1 1) i=[]) ↔ (a&&b)=true := by
  rw [recognizes]
  cases a <;> cases b <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Drive
