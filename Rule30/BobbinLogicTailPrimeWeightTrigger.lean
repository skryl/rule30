import Rule30.BobbinLogicTailPrimeWeightSix
import Rule30.ComplexityTrigger

/-! An actual three-position trigger. The arithmetic head stays intact on counts zero through five. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048


namespace Weight.Six

variable {x s : Tape} {n m k i : Nat} {u v : Trace} {w : Tape → Tape}

def front : List Tile := [2,2]
def back : List Tile := [0,1,0,0,0,0]

private def beginWord : List Hop := [
    ⟨2,[(14,digits "22120121220122021201")],digits "2001220122"⟩,
    ⟨2,[(14,digits "22120121220122120000")],digits "20020200212"⟩]

private def activeWord : List Hop := [
    ⟨1,[],digits "20212122"⟩,
    ⟨1,[],digits "2002122121"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩]

private def idleWord : List Hop := [
    ⟨1,[],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

theorem begin_ok : Trio.Panel (register false) (pattern 4) (tape front) 68 4 := by
  have e : valid (pattern 4) (register false) front beginWord=true := by decide +kernel
  exact verify e

theorem end_ok (j : Fin 6) :
    Trio.Panel (pattern (output j)) (register (decide (j.val=0))) (tape back) 90 5 := by
  by_cases z : j.val=0
  · rw [output,if_pos z,decide_eq_true z]
    have e : valid (register true) (pattern 3) back activeWord=true := by decide +kernel
    exact verify e
  rw [output,if_neg z,decide_eq_false z]
  have e : valid (register false) (pattern 1) back idleWord=true := by decide +kernel
  exact verify e

private theorem carry (p : Trio.Panel u v w m k)
    (hn : 2≤n) (a : Distance x n i) (b : Mark (steps x (12*i)) n u)
    (l : drop x n=w (reserve k s)) :
    Distance (steps x (12*k)) (n+m) i ∧ Mark (steps (steps x (12*k)) (12*i)) (n+m) v ∧
      drop (steps x (12*k)) (n+m)=s := by
  have e : drop (steps x (12*i)) n=w (fillTrace (stack i) (reserve k s)) := by
    rw [Repeat.before,show trace _ _ _=stack i from a,l]
    exact p.shift _ _
  obtain ⟨g,r⟩ := p.issue hn b e
  have y : Distance x (n+m) (k+i) := by
    rw [Distance,Nat.add_comm k i,Nat.mul_add,steps_add,Nat.add_comm (12*i),
      Profile.join,reverse_cancel,show trace _ _ _=_ from g,
      show trace _ _ _=_ from p.through a e,←append_train,Nat.add_comm k i]
  refine ⟨y.split.2,?_,?_⟩
  · rw [←steps_add,Nat.add_comm (12*k),steps_add]
    exact r
  rw [Repeat.before,show trace _ _ _=stack k from y.split.1,p.after l,reserve,Repeat.packed]

def pack (s : Tape) := tape front (reserve 4 (load (tape back (reserve 5 s))))

theorem works (hn : 2≤n) (hi : i<6) (h : Running x n i false)
    (d : drop x n=pack s) :
    Running (steps x 292) (n+422) i (decide (i=0)) ∧ drop (steps x 292) (n+422)=s := by
  obtain ⟨a,b,q⟩ := carry begin_ok hn h.pulses h.mark d
  obtain ⟨r,t⟩ := step (i:=⟨i,hi⟩) (by omega) ⟨a,b⟩ q
  obtain ⟨g,y,z⟩ := carry (end_ok ⟨i,hi⟩) (by omega) r.pulses r.marker t
  exact ⟨⟨by rw [←steps_add,←steps_add] at g;exact g,
    by rw [←steps_add,←steps_add,←steps_add,←Nat.add_assoc,←Nat.add_assoc] at y
       rw [←steps_add];exact y⟩,
    by rw [←steps_add,←steps_add] at z;exact z⟩

/-- This fixed device loses all excess pulses above five. -/
theorem clamp (hn : 2≤n) (h : Running x n i false) (d : drop x n=pack s) :
    Running (steps x 292) (n+422) (min i 5) (decide (i=0)) ∧
      drop (steps x 292) (n+422)=s := by
  by_cases l : i<6
  · rw [Nat.min_eq_left (by omega : i≤5)]
    exact works hn l h d
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤i)
  rw [Nat.min_eq_right (by omega : 5≤6+k),decide_eq_false (by omega : 6+k≠0)]
  obtain ⟨a,b,q⟩ := carry begin_ok hn h.pulses h.mark d
  obtain ⟨r,t⟩ := saturated (by omega) ⟨a,b⟩ q
  obtain ⟨g,y,z⟩ := carry (end_ok 5) (by omega) r.pulses r.marker t
  exact ⟨⟨by rw [←steps_add,←steps_add] at g;exact g,
    by rw [←steps_add,←steps_add,←steps_add,←Nat.add_assoc,←Nat.add_assoc] at y
       rw [←steps_add];exact y⟩,
    by rw [←steps_add,←steps_add] at z;exact z⟩

def trigger : Rule30.Complexity.Sweep.Trigger 3 := ⟨292,422,pack,works⟩

end Weight.Six
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
