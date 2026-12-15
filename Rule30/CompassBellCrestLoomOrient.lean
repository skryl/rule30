import Rule30.CompassBellCrestLoomExec

/-!
Two fixed input probes read each operand digit. Read the front
half from its start and the complementary half from its end.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

def orient (g : Bool) (u : Word) := if g then u.reverse.map (!·) else u
def lane (h : Nat) (g : Bool) (m : Nat) := orient g (core h g (!g) m)
def other (h : Nat) (g : Bool) (m : Nat) := orient g (core h g g m)
def offset : Nat → Nat → Nat
  | h,0 => depth h
  | 0,_+1 => 0
  | h+1,j+1 => 2*offset h j+1

theorem orientSize (g : Bool) (u : Word) : (orient g u).length=u.length := by
  cases g <;> simp [orient]

theorem orientTwice (g : Bool) (u : Word) :
    orient g (twice u)=twice (orient g u) := by
  cases g
  · rfl
  simp only [orient,if_true,twice,List.reverse_flatMap,List.map_flatMap,List.flatMap_map]
  rfl

theorem orientPad (g d : Bool) (u : Word) :
    orient g (pad g d u)=pad false d (orient g u) := by
  cases g
  · rfl
  cases d
  · change orient true (dead++twice u)=twice (orient true u)++dead
    rw [←orientTwice]
    simp only [orient,if_true,List.reverse_append,List.map_append]
    rfl
  exact orientTwice true u

theorem laneStep (h : Nat) (g : Bool) (m : Nat) :
    lane (h+1) g m=add true (bit (h+1) g m)
      (pad false (bit h g (m/2)) (lane h g (m/2))) := by
  rw [lane,lane,core,←orientPad]
  cases g
  · rfl
  cases bit (h+1) true m
  · rfl
  simp [orient,add]

theorem otherStep (h : Nat) (g : Bool) (m : Nat) :
    other (h+1) g m=add false (bit (h+1) g m)
      (pad false (bit h g (m/2)) (other h g (m/2))) := by
  rw [other,other,core,←orientPad]
  cases g
  · rfl
  cases bit (h+1) true m
  · rfl
  simp [orient,add]

theorem laneSize (h : Nat) (g : Bool) (m : Nat) :
    (lane h g m).length=depth h+(bit h g m).toNat := by
  rw [lane,orientSize,coreSize]

theorem otherFirst (h : Nat) (g : Bool) (m : Nat) : ∃u,other h g m=false::u := by
  induction h generalizing m with
  | zero => cases g <;> exact ⟨[true],rfl⟩
  | succ h ih =>
    obtain ⟨v,t⟩ := ih (m/2)
    rw [otherStep,t]
    cases bit (h+1) g m <;> cases bit h g (m/2) <;>
      simp [add,pad,twice]

theorem laneLow (h : Nat) (g : Bool) (m : Nat) (v : Word) :
    (lane h g m++false::v)[depth h]?=some (bit h g m) := by
  cases h
  · cases g <;> rfl
  case succ h =>
    rw [laneStep,add]
    have a := padSize false _ (laneSize h g (m/2))
    rw [show 2*(depth h+1)=depth (h+1) from rfl] at a
    cases bit (h+1) g m
    · rw [if_neg (by decide),List.getElem?_append_right (by omega),a,Nat.sub_self];rfl
    rw [if_pos rfl,if_pos rfl,List.append_assoc,List.getElem?_append_right (by omega),a,
      Nat.sub_self];rfl

theorem offsetBound {h j : Nat} (e : j<h) : offset h j≤depth h := by
  induction h generalizing j with
  | zero => omega
  | succ h ih =>
    cases j
    · exact Nat.le_refl _
    case succ j =>
      have a := ih (j:=j) (by omega)
      rw [offset,depth];omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
