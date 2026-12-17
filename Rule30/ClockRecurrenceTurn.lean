import Rule30.ClockRecurrenceStock
import Rule30.ClockPipelineChange

/-!
A reset restores the entire future program on the rays strictly
below the new flag. Earlier writes on higher rays are unrestricted.
-/
namespace Rule30.ClockRecurrence
open ClockPipeline (Stage change)
open Quad.Glider.Courier (Below)
open ClockAlarm (shift)
open Ruler (frame)

def seed (p : Stream) (k : Nat) (s : Bool) : Row :=
  fun i => if i=0 then s else stock p k i

def Loaded (p : Stream) (k : Nat) (x : Row) := Below x (stock p k) 0

def turn (x : Row) (t d : Nat) :=
  shift (frame x t) (-(d:Int))

variable {x : Row} {p : Stream} {k : Nat}

theorem init (p : Stream) (k : Nat) (s : Bool) : Loaded p k (seed p k s) :=
  fun i hi => if_neg (by omega)

theorem literal (p : Stream) (k : Nat) (i : Int) :
    seed p k true i≠seed p k false i ↔ i=0 := by
  by_cases h : i=0 <;> simp [seed,h]

theorem Loaded.edit (h : Loaded p k x) : Loaded p k (change x 0) := by
  intro i hi
  rw [change,if_neg (by omega)]
  exact h i hi

theorem Loaded.enter (h : Loaded p k x) :
    (p k).plant (-(span (p k):Int)) x
      (shift (stock p (k+1)) (span (p k)))=x := by
  funext i
  by_cases l : i<0
  · rw [h _ l,more p k,place]
    exact (p k).common _ _ _ _ i (by rw [pin];exact l)
  exact (p k).high _ _ _ _ (by rw [pin];omega)

theorem Loaded.advance (h : Loaded p k x) (v : (p k).Valid (x 0)) :
    let y := turn x (p k).ticks (span (p k))
    Loaded p (k+1) y ∧ y 0=(p k).answer (x 0) := by
  have w : x ((p k).pin (-(span (p k):Int)))=x 0 := by rw [pin]
  have a := Stage.deliver w v (shift (stock p (k+1)) (span (p k)))
  rw [h.enter] at a
  constructor
  · intro i hi
    rw [turn,shift,a.2 _ (by omega),shift,show i+ -(span (p k):Int)+span (p k)=i by omega]
  · have z := a.1 0 (by decide)
    rw [turn,shift,Int.zero_add]
    rw [Int.natCast_zero,Int.add_zero] at z
    cases q : (p k).answer (x 0) <;> rw [q] at z <;> exact z

theorem turn_add (x : Row) (t u d e : Nat) :
    turn x (t+u) (d+e)=turn (turn x t d) u e := by
  funext i
  simp only [turn,shift,Ruler.add]
  change run (frame x t) u _=run (shift (frame x t) (-(d:Int))) u _
  rw [ClockAlarm.translate]
  congr 1
  omega

end Rule30.ClockRecurrence
