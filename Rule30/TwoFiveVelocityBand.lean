import Rule30.TwoFiveRearm

/-! A guarded arithmetic bit chooses two different Compass motions
on one common period-101 background. No restriction is needed on
the data above the input guard. -/
namespace Rule30.Two.Feedback.Five.Velocity
open Rotor.Front (Fits shift)
open Rotor.Front.Pair.Compass
open DoubleTape.Direction.Gapped (Band)
open Ruler (frame)

def word : Nat := 6805201953411600881478054024589446163854737619

def Armed (x : Row) := Fits x (-156) 156 word ∧ x 1=true
def head (x : Row) := shift (frame x 78) (-143)
def loc (q : Bool) : Int := if q then -5 else 0
def mode (q : Bool) : Form := if q then .right else .left

private def raw (q : Bool) : Band := ⟨158, word ||| ((q.toNat+2) <<< 156)⟩

private theorem front (q : Bool) (i : Fin 13) (early : (-13:Int)+i<loc q) :
    ((raw q).after 78).Shows i.val (stock 0 (-13+i)) := by
  decide +revert +kernel

private theorem west (i : Fin 25) :
    ((raw false).after 78).Shows (13+i.val) (Form.left.word.testBit i.val) := by
  decide +revert +kernel

private theorem context (i : Fin 6) :
    ((raw false).after 78).Shows (38+i.val) ((Form.left.group.word 5).testBit i.val) := by
  decide +revert +kernel

private theorem east (i : Fin 5) :
    ((raw true).after 78).Shows (8+i.val) (Form.right.word.testBit i.val) := by
  decide +revert +kernel

variable {x : Row} {q : Bool}

private theorem raw_run (h : Armed x) (hq : x 0=q) :
    ((raw q).after 78).Has (frame x 78) (-156) := by
  have fit : Fits x (-156+↑(156:Nat)) 2 (q.toNat+2) := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change x 0=_
      rw [hq]
      cases q <;> decide
    change x 1=_
    rw [h.2];cases q <;> decide
  have f : (raw q).Has x (-156) := h.1.join fit (by decide)
  exact f.run _

theorem Armed.clean (h : Armed x) (hq : x 0=q) (i : Int) (lo : -13≤i) (hi : i<loc q) :
    head x i=stock 0 i := by
  have stop : loc q≤0 := by cases q <;> decide
  let k := (i+13).toNat
  have klt : k<13 := by unfold k;omega
  have eq : (-13:Int)+k=i := by unfold k;omega
  have v := (raw_run h hq).showBit (front q ⟨k,klt⟩ (by dsimp;omega))
  dsimp only at v
  rw [eq] at v
  rw [head,shift,show i+ -143= -156+↑k by omega,v]

theorem Armed.form (h : Armed x) (hq : x 0=q) : Head (mode q) (head x) (loc q) := by
  have b := raw_run h hq
  cases q with
  | false =>
    refine ⟨?_,⟨5,by decide,?_⟩⟩
    · intro i hi
      change i<25 at hi
      change head x (0+i)=_
      rw [head,shift,show (0:Int)+i+ -143= -156+↑(13+i:Nat) by omega]
      exact b.showBit (west ⟨i,hi⟩)
    intro i hi
    change i<6 at hi
    change head x (0+↑(25:Nat)+i)=_
    rw [head,shift,show (0:Int)+↑(25:Nat)+i+ -143= -156+↑(38+i:Nat) by omega]
    exact b.showBit (context ⟨i,hi⟩)
  | true =>
    refine ⟨?_,⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩
    intro i hi
    change i<5 at hi
    change head x (-5+i)=_
    rw [head,shift,show (-5:Int)+i+ -143= -156+↑(8+i:Nat) by omega]
    exact b.showBit (east ⟨i,hi⟩)

theorem Armed.lane (h : Armed x) (hq : x 0=q)
    (low : ∀ i< -13, head x i=stock 0 i) :
    Lane (mode q) (head x) 0 (loc q) := by
  refine ⟨by unfold Aligned;cases q <;> decide,h.form hq,?_⟩
  intro i hi
  rw [Bool.false_and,Bool.xor_false]
  by_cases lo : i< -13
  · exact low _ lo
  exact h.clean hq _ (by omega) hi

end Rule30.Two.Feedback.Five.Velocity
