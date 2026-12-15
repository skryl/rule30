import Rule30.DoubleTapePentTempoRun
import Rule30.DoubleTapePentWatchGuard
import Rule30.DoubleTapePentUniversal

/-!
The last literal of each stage also carries its report. Five
identity commands mark it, costing 365 ticks. All other literals
are unchanged. The western stream can still require infinite data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
open Rule30.Two
open Reach.First.Flow (Stages answers)
open Circuit (request)
open Watch (pad pad_next)
open Flash (alarm)
set_option Elab.async false
variable {α : Type}

def plan (f : Stages α) (v : α → Bool) : Stream := fun i =>
  let p := Flow.stream f v i
  if Flow.marked f (i+1) then pad p else p

def test (f : Stages α) (v : α → Bool) (b : Bool) := Stream.input (plan f v) (request b)
def finite (f : Stages α) (v : α → Bool) (b : Bool) (h : Nat) :=
  Flash.input (plan f v) (Flow.count f h) (request b)
def date (f : Stages α) (h : Nat) := 6201*(Flow.count f h-1)+365*h+1118

theorem cost (f : Stages α) (v : α → Bool) (i : Nat) :
    (plan f v i).device.cost=if Flow.marked f (i+1) then 10 else 5 := by
  simp only [plan,Flow.stream]
  split <;> rfl

theorem mixed (f : Stages α) (v : α → Bool) : Mixed (plan f v) := by
  intro i
  rw [cost]
  split <;> unfold Allowed <;> omega

theorem marked (f : Stages α) (v : α → Bool) (i : Nat) :
    (plan f v i).device.cost=10 ↔ ∃ h,i+1=Flow.count f h := by
  rw [cost,←Flow.mark]
  split <;> simp_all

theorem equivalent (f : Stages α) (v : α → Bool) (s : State) (i : Nat) :
    Stream.state (plan f v) s i=Stream.state (Flow.stream f v) s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Stream.state,ih,Stream.state,plan]
    split
    · exact pad_next _ _
    rfl

theorem query (f : Stages α) (v : α → Bool) (j : Int) :
    test f v false j≠test f v true j ↔ j= -2 := Stream.single _ _

theorem mono (f : Stages α) {j h : Nat} (l : j≤h) : Flow.count f j≤Flow.count f h := by
  obtain ⟨w,e⟩ := Reach.First.Flow.later f l
  rw [Flow.counted,Flow.counted,Reach.First.Flow.count,Reach.First.Flow.count,e,
    List.length_append]
  omega

theorem earlier (f : Stages α) {j h : Nat} (l : j<h) : Flow.count f j<Flow.count f h :=
  Nat.lt_of_lt_of_le (Flow.grows f j) (mono f l)

theorem clock (f : Stages α) (v : α → Bool) (i h : Nat)
    (up : i<Flow.count f h) (low : ∀ k<h,Flow.count f k≤i) :
    Stream.clock (plan f v) i=6201*i+365*h := by
  induction i generalizing h with
  | zero =>
    have : h=0 := by
      by_cases z : h=0
      · exact z
      have := low 0 (by omega)
      have := Flow.bound f 0
      omega
    subst h
    rfl
  | succ i ih =>
    rw [Stream.clock,Loop.period,cost]
    split
    next e =>
      obtain ⟨k,g⟩ := (Flow.mark _ _).mp e
      have a : k<h := by
        by_cases z : k<h
        · exact z
        have := mono f (show h≤k by omega)
        omega
      have b : h=k+1 := by
        by_cases z : h=k+1
        · exact z
        have := low (k+1) (by omega)
        have := Flow.grows f k
        omega
      rw [ih k (by omega) (fun j l => by have := earlier f l;omega)]
      omega
    next e =>
      rw [ih h (by omega) (fun k l => by
        have z := low k l
        have w : i+1≠Flow.count f k := fun r => e ((Flow.mark _ _).mpr ⟨k,r⟩)
        omega)]
      omega

theorem at_mark (f : Stages α) (v : α → Bool) {i h : Nat} (g : i+1=Flow.count f h) :
    stamp (plan f v) i=date f h := by
  rw [stamp,(marked _ _ _).mpr ⟨h,g⟩,clock f v i h (by omega)
    (fun k l => by have := earlier f l;omega),date,Flash.elapsed]
  omega

theorem total (f : Stages α) (v : α → Bool) (h : Nat) :
    Stream.clock (plan f v) (Flow.count f h)=6201*Flow.count f h+365*(h+1) :=
  clock _ _ _ _ (Flow.grows _ _) (fun k l => mono _ (by omega))

variable {f : Stages α} {v : α → Bool} {a : Nat → Bool}

theorem events (u : answers f v a) (b : Bool) (t : Nat) :
    (alarm 10 0).fires (run (test f v b) t) ↔ ∃ h,t=date f h ∧ a h=b := by
  rw [test,live (mixed _ _) (show 10≤40 by decide)]
  constructor
  · rintro ⟨i,e,rfl,k⟩
    obtain ⟨h,g⟩ := (marked _ _ _).mp e
    rw [equivalent,g,Flow.state u] at k
    exact ⟨h,at_mark _ _ g,k⟩
  rintro ⟨h,rfl,w⟩
  have g : Flow.count f h-1+1=Flow.count f h := by have := Flow.bound f h;omega
  refine ⟨_,(marked _ _ _).mpr ⟨h,g⟩,(at_mark _ _ g).symm,?_⟩
  rwa [equivalent,g,Flow.state u]

theorem finite_events (u : answers f v a) (b : Bool) (n t : Nat) :
    (alarm 10 0).fires (run (finite f v b n) t) ↔ ∃ h,h≤n ∧ t=date f h ∧ a h=b := by
  rw [finite,report (mixed _ _) (show 10≤40 by decide)]
  constructor
  · rintro ⟨i,l,e,rfl,k⟩
    obtain ⟨h,g⟩ := (marked _ _ _).mp e
    rw [equivalent,g,Flow.state u] at k
    refine ⟨h,?_,at_mark _ _ g,k⟩
    by_cases z : h≤n
    · exact z
    have := earlier f (show n<h by omega)
    omega
  rintro ⟨h,l,rfl,w⟩
  have g : Flow.count f h-1+1=Flow.count f h := by have := Flow.bound f h;omega
  refine ⟨Flow.count f h-1,by have := mono f l;omega,
    (marked _ _ _).mpr ⟨h,g⟩,(at_mark _ _ g).symm,?_⟩
  rwa [equivalent,g,Flow.state u]

open Barrington.Uniform (values)
open Reach.First.Global (stages accepted_iff)
open Ray (Table)
variable {m : Nat}

def machine (p : Table m) (s : Ray.State m) (b : Bool) := test stages (values p s) b

theorem exact_time (p : Table m) (s : Ray.State m) (b : Bool) (t : Nat) :
    (alarm 10 0).fires (run (machine p s b) t) ↔
      ∃ d,t=date stages d ∧ (Universal.ready p s d ↔ b=true) := by
  rw [machine,events (Reach.First.Global.answers p s)]
  apply exists_congr
  intro d
  rw [Bool.eq_iff_iff,accepted_iff]
  rfl

theorem eventually (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔ (alarm 10 0).eventually (machine p s true) := by
  rw [Universal.halts,Detector.eventually]
  simp only [Universal.sample,exact_time]
  exact ⟨fun ⟨d,h⟩ => ⟨_,d,rfl,h⟩,fun ⟨_,d,_,h⟩ => ⟨d,h⟩⟩

theorem bound (d : Nat) :
    date stages d≤6201*(5+(d+1)*(d+1)+2*(d+1))+365*d+1118 := by
  have u := Reach.First.Global.size d
  rw [date,Flow.counted]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tempo
