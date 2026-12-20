import Rule30.LampStopOctaveLookupEdit
import Rule30.LampStopOctaveBinary

/-!
A fixed leading weight separates the two address banks, even at zero.
A binary X scan can use its physically generated zero test to select
between two operations on an independent tally Y. The lookup labels
depend only on the operation and the capacity of Y.
-/
namespace Rule30.LampStop.Octave.Lookup
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Wander (time)

def banks (n : Nat) (f : Bool → Nat → Bool) (i : Nat) :=
  if i≤n then f true (n-i) else f false (i-(n+2))

def indexed (y : List Bool) (f : Bool → Nat → Bool) : Stage :=
  ⟨true::y,banks y.length f⟩

theorem address (y : List Bool) (f : Bool → Nat → Bool) (d : Bool) :
    (indexed y f).address d=if d then y.length-y.count true else y.length+y.count true+2 := by
  cases d <;> simp [indexed,Stage.address,index,List.count_cons] <;> omega

theorem fetch (y : List Bool) (f : Bool → Nat → Bool) (d : Bool) :
    (indexed y f).fetch d=f d (y.count true) := by
  have a := List.count_le_length (a:=true) (l:=y)
  rw [Stage.fetch,address]
  cases d <;> simp only [Bool.false_eq_true,if_false,if_true,indexed,banks]
  · rw [if_neg (by omega)]
    congr 1
    omega
  rw [if_pos (by omega)]
  congr 1
  omega

def zero (i : Fin 8) := decide (i.val=0)
def scan (x : List Bool) := dispatch (Three.stream Three.shift x) zero

theorem zero_test (x : List Bool) :
    zero (execute (Three.stream Three.shift x) (Three.count 0))=decide (Three.value x=0) := by
  rw [Three.counted]
  unfold zero Three.count Three.value
  simp <;> omega

theorem selected (x y : List Bool) (f : Bool → Nat → Bool) (u : List Stage) :
    let d := decide (Three.value x=0)
    let s := indexed y f
    let z := load (Three.count 0) (scan x) (s::u)
    let t := date (elapsed (scan x)) [s] u d
    Path.Report z (stations u) t (f d (y.count true)) ∧
      Active (run z t) u (f d (y.count true)) := by
  have e : execute (scan x) (Three.count 0)=pin (decide (Three.value x=0)) := by
    rw [scan,dispatch,execute_append,correct,zero_test]
  have h := station (Three.count 0) (scan x) [indexed y f] u e
  simpa only [List.cons_append,List.nil_append,compute,fetch] using h

theorem alternate (x y : List Bool) (f : Bool → Nat → Bool) :
    let d := decide (Three.value x=0)
    let s := indexed y f
    let z := load (Three.count 0) (scan x) [s]
    let t := date (elapsed (scan x)) [] [s] d
    Path.Report z (stations [s]) t d ∧
    (∀b,Path.Report (put (run z t) (stations [s]) b) 0 (time b (trail [s] [] b))
      (f b (y.count true))) := by
  have h := edit (Three.count 0) (Three.stream Three.shift x) zero [] [indexed y f] (by simp)
  simpa only [scan,zero_test,compute,fetch,List.nil_append] using h

end Rule30.LampStop.Octave.Lookup
