import Rule30.TwoReachEastBranch
import Rule30.TwoReachDwellTail

/-!
A physical branch on the exact first-halt test of any two-counter
machine. Each stage boundary permits an independent datum, whose first
copy can be reversed live or in the original input stream.
The altered branch enters the same unconsumed program. The finite
support conclusion retains the existential cutoff of Resident.
-/
namespace Rule30.Two.Reach.East
open Feedback.Five
open Feedback.Five.Serial (Input words)
open First
open First.Resident (Silent reach)
open Barrington.Uniform (values)
open Duplex (stream alternate entry)

def patch (f : Input) (k : Nat) : Encoding :=
  let r := reach (939+633*k)
  Feedback.patch Feedback.period (fun _ => -↑r) (fun _ => r+8) (fun _ => Dense.row f 4)

theorem finite {f : Input} {k : Nat} (h : Silent f k) : (patch f k).row []=Dense.row f 4 := by
  have exterior := Resident.silent_tail h
  let r := 939+633*k
  apply Feedback.patched
  · intro i hi
    change i < -↑(reach r) at hi
    have e : r≤reach r := by unfold reach;omega
    rw [exterior i (by unfold r at e hi;omega),Dwell.profile,if_pos (by unfold reach at hi;omega),
      Recurrent.ground,if_pos (by unfold reach at hi;omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,reach]
    congr 1
    unfold reach at hi
    omega
  intro i hi
  change -↑(reach r)+↑(reach r+8:Nat)≤i at hi
  rw [Dense.row,if_neg (by omega),if_neg (by omega)]

theorem quiet {a f : Input} {k l : Nat} (u : Silent a k) (v : Silent f l) :
    Silent (stream a f) (11*max k l) := by
  intro j h
  rw [stream,u (j/11) (by omega),v (j/11) (by omega),ite_self]

theorem quiet_flip {f : Input} {k : Nat} (v : Silent f k) (n : Nat) :
    Silent (Switch.flip f n) (max k (n+1)) := by
  intro j h
  rw [Switch.flip,if_neg (by omega),v _ (by omega)]

namespace Test
variable {m : Nat} (p : Ray.Table m) (s : Ray.State m) (a : Input)

def count (t : Nat) := Flow.count Resident.stages t
def data (t : Nat) := a (count t)
def program := stream a (Resident.feed p s)
def changed (t : Nat) := alternate a (Resident.feed p s) (count t)
def board := Dense.row (program p s a) 4
def switched (t : Nat) := Dense.row (changed p s a t) 4
def halt (t : Nat) := Global.accepted (values p s) t

theorem answer (t : Nat) :
    eval (words (Resident.feed p s) (count t)) 4=entry (halt p s t) := by
  rw [count,Resident.answer,halt]
  cases Global.accepted (values p s) t <;> rfl

theorem exact (t : Nat) :
    run (switched p s a t) (429*count t)=
      Recurrent.toggle (run (board p s a) (429*count t)) (-198*↑(count t)-1) :=
  Duplex.now _ _ _ _

theorem branch (t k : Nat) :
    Held (Switch.atSlot (changed p s a t) 4 (11*count t+10+k))
      (Dense.tape (Dense.drop (Duplex.continuation a (Resident.feed p s) (count t)) k))
      (eval (words (Duplex.continuation a (Resident.feed p s) (count t)) k)
        (Duplex.write (halt p s t) (data a t))) :=
  Duplex.follow (answer p s t) a k

theorem separate (t k : Nat) :
    (∃ i : Nat, i<8 ∧
      Switch.atSlot (changed p s a t) 4 (11*count t+1+k) i≠
      Switch.atSlot (program p s a) 4 (11*count t+1+k) i) ↔
        ∃ j, Global.release m j≤t+1 ∧ stopped p (iterateSource (step p) s j) := by
  rw [← Global.accepted_iff,← halt]
  have v := Duplex.persistent (answer p s t) a k
  unfold changed program
  rw [show halt p s t=true ↔ ¬halt p s t=false by cases halt p s t <;> decide,← v]
  simp only [Classical.not_forall,exists_prop,ne_eq]

theorem bounded (h k : Nat) :
    let t := Global.epoch m h
    (∃ i : Nat, i<8 ∧
      Switch.atSlot (changed p s a t) 4 (11*count t+1+k) i≠
      Switch.atSlot (program p s a) 4 (11*count t+1+k) i) ↔
        ∃ j, j≤h ∧ stopped p (iterateSource (step p) s j) := by
  intro t
  rw [separate,← Resident.sample]
  exact Resident.bounded _ _ _

theorem right (t : Nat) :
    let n := 11*count t+10
    run (switched p s a t) (39*n) (7-18*(n:Int))=(!halt p s t) ∧
    run (switched p s a t) (39*n) (3-18*(n:Int))=(halt p s t && !data a t) := by
  intro n
  have g := Duplex.branch (answer p s t) a
  have u := (g.data 7 (by decide)).symm
  have v := (g.data 3 (by decide)).symm
  unfold Switch.atSlot Recurrent.frame at u v
  rw [Int.zero_add,show 13*(3*(11*count t+10))=39*n by unfold n;omega,
    show 6*↑(3*(11*count t+10):Nat)=18*(n:Int) by unfold n;omega] at u v
  have rules : ∀ b c : Bool,
      (packet (Duplex.write b c)).testBit 7=(!b) ∧
      (packet (Duplex.write b c)).testBit 3=(b && !c) := by decide +kernel
  exact ⟨u.trans (rules _ _).1,v.trans (rules _ _).2⟩

/-- A common finite patch bound exists. The unknown last possible
Resident release is still needed to select this bound. -/
theorem supported {a : Input} {k : Nat} (u : Silent a k) (s : Ray.State m) :
    ∃ l, ∀ p : Ray.Table m,
      (patch (program p s a) l).row []=board p s a ∧
      ∀ t, (patch (changed p s a t) (max l (11*count t+1))).row []=switched p s a t := by
  obtain ⟨n,g⟩ := Resident.eventual s
  refine ⟨11*max k (count n),fun p => ?_⟩
  have v : Silent (program p s a) (11*max k (count n)) := quiet u (g p)
  exact ⟨finite v,fun _ => finite (quiet_flip v _)⟩

end Test
end Rule30.Two.Reach.East
