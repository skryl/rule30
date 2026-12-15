import Rule30.ForwardLoomCadence

/-! At the end of the prefix, exactly k of the V tokens are
newly written. At all earlier times the tape is nonempty. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live plus)
open Spark.Source (group cfg program join tape countU countV Stops)

def tail (n j : Nat) := tape (countU n j) (2*(n+1)-j)
def extra (n : Nat) := group false (n+1)
def input (n j : Nat) (s : Flags) := pad s++tail n j
def full (n : Nat) (s : Flags) := input n (n+1) s

variable (n : Nat) {j : Nat} {s : Flags}

theorem lengthTail (l : j≤n+1) : (tail n j).length=10*(n+1) := by
  rw [tail,Spark.Source.length]
  unfold countU;omega

theorem lengthIn (h : valid n s) (l : j≤n+1) : (input n j s).length=size n := by
  rw [input,List.length_append,width h,lengthTail n l]
  unfold size span;omega

theorem complete (l : j≤n+1) : tail n j++extra n=Spark.Source.input n j := by
  rw [tail,extra,Spark.Source.input,tape,tape,List.append_assoc,←join]
  rw [show 2*(n+1)-j+(n+1)=countV n j by unfold countV;omega]

theorem written (h : valid n s) (l : j≤n+1) :
    state program (input n j s) (span n)=CTS.initial program (Spark.Source.input n j) := by
  change Spark.Source.atStep (cfg 0 (pad s++tail n j)) (span n)=_
  rw [show span n=4*s.length by rw [h.1,span];omega,pass,h.2,←complete n l];rfl

theorem rest (h : valid n s) (l : j≤n+1) (i : Nat) :
    state program (input n j s) (span n+i)=state program (Spark.Source.input n j) i := by
  rw [state,plus]
  exact congrArg (fun x => iterateSource CTS.next x i) (written n h l)

theorem prior (h : valid n s) (l : j≤n+1) : live program (input n j s) (span n) := by
  intro i g
  apply Spark.Source.before
  change i<(input n j s).length
  rw [lengthIn n h l]
  unfold span at g;unfold size;omega

theorem earlier (h : valid n s) (l : j≤n+1) : live program (input n j s) (index n) := by
  intro i u
  by_cases d : i<span n
  · exact prior n h l i d
  rw [show i=span n+(i-span n) by omega,rest n h l]
  exact Spark.Source.earlier n l _ (by unfold index at u;omega)

theorem first (h : valid n s) : Stops (CTS.initial program (full n s)) (index n) := by
  refine ⟨?_,earlier n h (Nat.le_refl _)⟩
  change CTS.halted (state program (input n (n+1) s) (span n+Spark.Source.index n))
  rw [rest n h (Nat.le_refl _)]
  exact Spark.Source.terminal n

theorem permanent (h : valid n s) (l : j<n+1) (i : Nat) :
    ¬CTS.halted (state program (input n j s) i) := by
  by_cases d : i<span n
  · exact prior n h (Nat.le_of_lt l) i d
  rw [show i=span n+(i-span n) by omega,rest n h (Nat.le_of_lt l)]
  exact Spark.Source.permanent n l _

theorem classification (h : valid n s) (l : j≤n+1) :
    Spark.Source.stops (input n j s) ↔ j=n+1 := by
  rcases Nat.lt_or_eq_of_le l with g|g
  · exact iff_of_false (fun ⟨i,a⟩ => permanent n h g i a) (Nat.ne_of_lt g)
  subst j;exact iff_of_true ⟨_,(first n h).1⟩ rfl

theorem formula : index n=32*(n+1)-4*Spark.Source.pop (n+1) := by
  rw [index,span,Spark.Source.formula]
  have := Spark.Source.popSmall (n+1);omega

end Rule30.ForwardLoom.Cadence
