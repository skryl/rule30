import Rule30.HiddenFollowDeadlineCheck

/-!
A zero test on an arbitrary natural delay yields a live cell at
tick 1040 in both branches. The receiver and its western output
clock are independent of the delay.
-/
namespace Rule30.HiddenFollow.Phase.Deadline
open HiddenTile
open HiddenTile.Fir (view)
open Packet (Has evolve)
open Bridge (Arrival)
open Ruler (frame)

set_option exponentiation.threshold 1000

def Ready (x : Row) (j : Int) := Strip x (j-738) 738 (layer 0)
def Input (x : Row) (j : Int) (now : Bool) :=
  if now then State.low.On x j else ∀k<34, Border (frame x k) j (18+k)

variable {x : Row} {j : Int} {now : Bool} {t : Nat}

private theorem full (h : Ready x j) (k : t≤34)
    (v : ∀i<t, Border (frame x i) j (18+i)) :
    Strip (frame x t) (j-738) 738 (layer t) ∧
    ∀i<t, Border (frame x i) (j-738) (22+i) := by
  induction t with
  | zero => rw [Ruler.origin];exact ⟨h,fun i l => by omega⟩
  | succ t ih =>
    have a := steady ⟨t,by omega⟩
    obtain ⟨g,b⟩ := ih (by omega) (fun i l => v _ (by omega))
    obtain ⟨q,u,e⟩ := (v t (by omega)).small
    constructor
    · exact (Pace.join (l:=738) g u a.1).next.trim (by decide) (a.2.2 q e)
    intro i l
    by_cases m : i<t
    · exact b _ m
    rw [show i=t by omega]
    exact ⟨layer t,fun k l => g k (by omega),a.2.1⟩

private theorem start (h : Ready x j) (v : Input x j now) :
    Has (view (frame x (wait now)) (j-738)) 0 (size now) (seed now) ∧
    ∀i<wait now,Border (frame x i) (j-738) (22+i) := by
  cases now with
  | false =>
    obtain ⟨g,w⟩ := full (t:=34) h (by decide) v
    refine ⟨fun i l => ?_,w⟩
    rw [view,Int.zero_add]
    exact (g i l).symm
  | true =>
    have g : Has (view x (j-738)) 0 738 (layer 0) := by
      intro i l
      rw [view,Int.zero_add]
      exact (h i l).symm
    have b : State.low.On x j := v
    have a : Has (view x (j-738)) (0+↑(738:Nat)) State.low.width State.low.code := by
      intro i l
      rw [view,show j-738+(0+↑(738:Nat)+↑i)=j+↑i by omega]
      exact (b i l).symm
    rw [show wait true=0 by rfl,Ruler.origin]
    exact ⟨g.append a,fun i l => by omega⟩

theorem send (h : Ready x j) (v : Input x j now) :
    Arrival x (j-738) 22 (dest now) (time now) := by
  obtain ⟨g,u⟩ := start h v
  have e := verified now
  rw [check] at e
  rw [Bool.and_eq_true] at e
  obtain ⟨b,w⟩ := (TagRelay.Sixteen.Ending.begin g).advance e.2
  have k : wait now≤time now := by cases now <;> decide
  rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le k] at b
  refine ⟨?_,?_,by cases now <;> decide⟩
  · intro i l
    by_cases a : i<wait now
    · exact u i a
    have z : i-wait now<time now-wait now := by omega
    rw [show 22+i=22+wait now+(i-wait now) by omega]
    refine ⟨evolve (seed now) (i-wait now),?_,cleared e.1 z⟩
    intro n r
    have y := w _ z n r
    rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega)] at y
    exact y
  intro i l
  have f := b i l
  rw [Int.zero_add] at f
  exact f.symm

theorem natural (h : Arrival x j 18 State.low (34*t)) : Input x j (decide (t=0)) := by
  cases t with
  | zero =>
    have q := h.2.1
    rw [Nat.mul_zero,Ruler.origin] at q
    exact q
  | succ t =>
    rw [decide_eq_false (by omega)]
    exact fun k l => h.1 k (by omega)

theorem sample (h : Ready x j) (v : Input x j now) (r : Tally.Section.sample.On x (j-738) 22) :
    Tap.Core (frame x 1040) (j-1932) now := by
  have a := send h v
  have y := Tap.enter a.2.1 ((r.wait a.1).rephase a.2.2)
  rw [←Ruler.add,show time now+(Tap.start (dest now)+1)=1040 by cases now <;> decide,
    show j-738-↑(span true)=j-1932 by change j-738-↑(1194:Nat)=_;omega,
    show Tap.value (dest now)=now by cases now <;> decide] at y
  exact y

theorem zero (h : Ready x j) (v : Arrival x j 18 State.low (34*t))
    (r : Tally.Section.sample.On x (j-738) 22) :
    run x 1040 (j-373)=decide (t=0) := by
  have g := (sample h (natural v) r).raw
  rwa [frame,show j-1932+519+↑(1040:Nat)=j-373 by omega] at g

end Rule30.HiddenFollow.Phase.Deadline
