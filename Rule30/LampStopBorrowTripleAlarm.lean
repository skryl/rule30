import Rule30.LampStopBorrowTripleBackground

/-!
A fixed moving pattern reports the result of a script starting at
the equality test for two. The pattern is absent on every false run.
The installation leaves a common period-36 west and arbitrary east.
-/
namespace Rule30.LampStop.Borrow.Triple
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Script (Job)

def monitor (j : Int) (x : Row) (w : List Bool) (v : List Job) :=
  scene j x true true true (align w) (Drum.play v)
def first (w : List Bool) (v : List Job) := 10*(align w).length+18+Drum.epoch v

theorem bounded_patch (j : Int) (x : Row) (w : List Bool) (v : List Job) :
    (∀i,i<j-2*↑(16+18*horizon w v:Nat) →
      monitor j x w v i=Drum.western j (Drum.stage 2) i) ∧
    (∀i,j+18≤i → monitor j x w v i=x i) := by
  refine ⟨?_,east _ _ _ _ _ _ _⟩
  intro i l
  rw [monitor,scene,if_pos (by omega)]
  exact (common w v).outside j i l

theorem all_time (j : Int) (x : Row) (w : List Bool) (v : List Job) (t : Nat) :
    Drum.alarm (monitor j x w v) (j+16) t ↔
      first w v≤t ∧ (t-first w v)%3=0 ∧ Script.value (decide (number w=2)) v=true := by
  have h : Mode.third.value true true true (align w)=decide (number w=2) := by
    apply Bool.eq_iff_iff.mpr
    rw [third_test,(padding _).1,decide_eq_true_eq]
  have s : Valid true true true := fun _ => rfl
  rw [monitor,signal _ _ s,h,first]
  have e := Drum.aligned v
  generalize 10*(align w).length+18 = u
  have a : u+Drum.epoch v≤t → (t-u)%3=(t-(u+Drum.epoch v))%3 := by omega
  by_cases p : u+Drum.epoch v≤t
  · rw [a p]
  simp [p]

theorem detects (j : Int) (x : Row) (w : List Bool) (v : List Job) :
    (∃t,Drum.alarm (monitor j x w v) (j+16) t) ↔ Script.value (decide (number w=2)) v=true := by
  constructor
  · rintro ⟨t,f⟩
    exact ((all_time _ _ _ _ _).mp f).2.2
  intro p
  exact ⟨first w v,(all_time _ _ _ _ _).mpr ⟨Nat.le_refl _,by simp,p⟩⟩

theorem exactly_two (j : Int) (x : Row) (w : List Bool) :
    (∃t,Drum.alarm (monitor j x w []) (j+16) t) ↔ number w=2 := by
  rw [detects,Script.value,decide_eq_true_eq]

end Rule30.LampStop.Borrow.Triple
