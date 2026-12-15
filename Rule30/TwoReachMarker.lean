import Rule30.TwoReachMarkerAlarm

/-!
Two marks, two retained bits and a controller-selected release.
The horizon-free theorem uses a moving observation frame on a
finite patch. The stationary and adaptive endings use separate
finite rows. An open stream of jobs has unboundedly many releases
and requires its own continuing supply of operands.
-/
namespace Rule30.Two.Reach.Marker
open Feedback.Five (Device detector)
open Feedback.Five.Adaptive (Card)
open High.Finish (Ready field send arrival lag gap width)
open Panel (choose)

theorem observe (a v : Bool) (x y n : Nat) :
    let i := index n
    let z := run ((install a v x y).row []) (time a i)
    let j := site a i
    (z (j+7)=true ↔ limit v x y<n) ∧
    (z (j+7)=true ∧ z (j+4)=true ↔
      stopped Source.table (Source.runPairs (Source.start v x y) n)) := by
  rw [fits]
  dsimp only
  exact ⟨by change sample a v x y n 7=true ↔ _;rw [(answer _ _ _ _ _).1,ready,decide_eq_true_eq],
    (exits a v x y n).2⟩

theorem recognizes (a v : Bool) (x y : Nat) :
    detector.eventually ((Alarm.program a v x y (x+y+1)).row []) ↔
      Halts (step Source.table) (stopped Source.table) (Source.start v x y) := by
  simp only [Detector.eventually,Alarm.complete,exists_eq_left]

namespace Engine

def cost (a : Bool) (n : Nat) := 3*position a (index n)+10
def date (a : Bool) (n k : Nat) (ds : List Card) (b : Bool) := 13*cost a n+2+lag k ds b
def start (a : Bool) (n k : Nat) (ds : List Card) (b : Bool) : Int :=
  2-6*(cost a n:Int)+lag k ds b-width k ds

theorem difference (a : Bool) (n k : Nat) (ds : List Card) :
    date a n k ds true=date a n k ds false+gap k ds ∧
    start a n k ds true=start a n k ds false+gap k ds ∧ 0<gap k ds := by
  obtain ⟨h,q⟩ := High.Finish.slower k ds
  unfold date start
  omega

theorem arrives (a v : Bool) {x y n : Nat} (p : x<n) (q : y<n) (k : Nat) (ds : List Card) :
    let b := verdict v x y
    Ready ds b (field (row a v x y n k ds) (date a n k ds b) (start a n k ds b)) := by
  have h := (timed a v p q k ds).resume
  have e : ∀ b z, arrival k ds b (send z (port (choose a x y n)))=
      field z (date a n k ds b) (start a n k ds b) := by
    intro b z
    funext j
    rw [High.Finish.coordinate,length_choice]
    dsimp only [field,date,start,cost]
    congr 1;omega
  rw [e] at h
  exact h

end Engine
end Rule30.Two.Reach.Marker
