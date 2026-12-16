import Rule30.DrumEastLampBranchTable

/-! A fresh input can select a bijective or a noninjective transition
on the two stored records. With D low, the restriction slot swaps them.
With D high, it sends (A,B) to (B,A AND B). -/
namespace Rule30.DrumEast.Lamp.Branch
open Recurrent (frame frame_add)
open DrumMirror.Rail (Held check)
open Roll (plain safePlain)
open Two.Feedback.Control.Dense (safe)
open Stream (left hand arrived)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

def restrict (a b d : Bool) := a && (b || !d)
def finish (f : Bool) := route f++plain 244
def after (f : Bool) := finish f++plain 81

theorem protectedFinish (f : Bool) : (finish f).all safe=true := by
  have e : ∀v,(route v).all safe=true := by decide +kernel
  rw [finish,List.all_append,e,safePlain];rfl

abbrev Valid (f a : Bool) := ∀ b c,
    let z := restrict a b (xor c f)
    check (size b z) (port b z) (finish f)
      (Gate.unpack 249 720 ((if f then reverse else straight) a b c)) 720 (hand a b c)=true

private theorem check0 : Valid false false := by decide +kernel
private theorem check1 : Valid false true := by decide +kernel
private theorem check2 : Valid true false := by decide +kernel
private theorem check3 : Valid true true := by decide +kernel

theorem valid : ∀f a, Valid f a
  | false,false => check0
  | false,true => check1
  | true,false => check2
  | true,true => check3

theorem mixedRank :
    (∀a b,restrict a b false=a) ∧ (∀a b,restrict a b true=(a && b)) ∧
    restrict true false true=restrict false false true ∧
    restrict true false false≠restrict false false false := by decide +kernel

variable {x : Row} {ys : List Nat} {a b c f : Bool}

theorem transfer (h : Held x (after f++ys) 720 (hand a b c)) :
    let z := restrict a b (xor c f)
    frame x 249 517=z ∧ Held (frame x 330) ys 690 (wide b z) := by
  rw [after,List.append_assoc] at h
  obtain ⟨p,u⟩ := release (h.pass (protectedFinish f) (valid f a b c))
  have q : (finish f).length=249 := by cases f <;> rfl
  rw [← frame_add,q] at u
  rw [q] at p
  exact ⟨p,u⟩

theorem slot (h : Held x ((left c++after f)++ys) 690 (wide a b)) :
    let z := restrict a b (xor c f)
    run (frame x 51) 8 11=a ∧ frame x 330 11=c ∧ frame x 579 517=z ∧
    Held (frame x 660) ys 690 (wide b z) := by
  rw [List.append_assoc] at h
  obtain ⟨e,l,u⟩ := arrived h
  obtain ⟨p,g⟩ := transfer u
  rw [← frame_add] at p g
  exact ⟨e,l,p,g⟩

/-- The western suffix is fixed. Changing a single pin can merge two
states on one branch and keep all four separate on the other. -/
theorem intervention (h : Held x (after f++ys) 720 (hand a b c)) (d : Bool) :
    let y := EdgeTrain.put x 11 (xor d f)
    let z := restrict a b d
    frame y 249 517=z ∧ Held (frame y 330) ys 690 (wide b z) := by
  have q : Held (EdgeTrain.put x 11 (xor d f)) (after f++ys) 720 (hand a b (xor d f)) := by
    constructor
    · intro i lo hi
      rw [EdgeTrain.put,if_neg (by omega)]
      exact h.tape i lo hi
    rw [← Stream.change a b c (xor d f)]
    exact DrumMirror.replace h.data 11 _
  have t := transfer q
  rw [show ∀u v : Bool,xor (xor u v) v=u by decide] at t
  exact t

end Rule30.DrumEast.Lamp.Branch
