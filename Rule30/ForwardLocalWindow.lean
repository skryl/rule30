import Rule30.ForwardLocalMeter
import Rule30.ForwardDuet

/-!
The pair tests a run of local zeros at a delayed time. If the
selected site was the left one, include its current sample as
well. This recognizes exactly the first strict clearance. All
the samples come from one ray, starting at the nominal strobe.
-/
namespace Rule30.ForwardLocal
open Ruler (frame)
open ForwardDelay (view along)
open ForwardPulse (rail)
open Rotor.Front.Pair.Compass
open Queue (data panel budget)
open CTS (Program)
open ForwardTandem (Aligned Cursor Film blank clear)
open ForwardDuet (distance)

theorem shifted (h : Nat) (l : Bool) (x : Row) (t : Nat) (r : Int) :
    signal h l (sample h l (view x h r) t) ↔
    h≤t ∧ ∀ i<h+l.toNat, frame (frame x t) i (r+offset l)=false := by
  rw [window]
  constructor
  · rintro ⟨a,u⟩
    refine ⟨a,?_⟩
    intro i b
    have k := u (t-h+i) (by omega) (by omega)
    rwa [along,view,show h+(t-h+i)=t+i by omega,Ruler.add] at k
  rintro ⟨a,u⟩
  refine ⟨a,?_⟩
  intro i b c
  rw [along,view,show h+i=t+(h+i-t) by omega,Ruler.add]
  exact u _ (by omega)

private theorem side (D : Nat) :
    rail (-2) (D/2)+offset (decide (D%2=1))= -2-(D:Int) := by
  by_cases e : D%2=1
  · rw [decide_eq_true e];simp [rail,offset];omega
  rw [decide_eq_false e];simp [rail,offset];omega

private theorem count {D : Nat} (h : 0<D) :
    D/2+(decide (D%2=1)).toNat=(D-1)/2+1 := by
  by_cases e : D%2=1
  · rw [decide_eq_true e,show true.toNat=1 from rfl];omega
  rw [decide_eq_false e,show false.toNat=0 from rfl];omega

theorem silent {x : Row} {D : Nat} (h : 0<D) (z : x (-3)=false) :
    (∀ i<(D-1)/2+1, frame x i (-2-↑D)=false) ↔ blank x (-2-↑D)=true := by
  rw [clear]
  constructor
  · intro a j lo hi
    by_cases e : j= -3
    · rwa [e]
    by_cases b : j= -2-(D:Int)
    · rw [b]
      simpa only [Ruler.origin] using a 0 (by omega)
    exact Timed.silence (x:=x) (r:= -2-↑D) (d:=(D-1)/2)
      (fun t u => a t (by omega)) j (by omega) (by omega)
  intro a t y
  by_cases e : t=0
  · rw [e,Ruler.origin]
    exact a _ (Int.le_refl _) (by omega)
  rw [frame,HeadBoundary.clear (by omega) (fun j lo hi => a j (by omega) (by omega)),
    a _ (by omega) (by omega),a _ (by omega) (by omega)]
  rfl

variable {p : Program} {L : Film} {a : Cursor} {s : Nat}

theorem third (p : Program) (s : Nat) : (panel p).stream s (-3)=false := by
  let q := panel p
  have k := ((q.blank _ _).mp ((q.reset s 0).mpr (by simp))).2
  have e := (q.geometry 0).2.1
  have t : 3≤q.distance 0 := by
    have : 5≤q.e.distance (q.i+0) := (q.deeper 0).room
    unfold Tally.Board.distance
    omega
  have r : q.source= -2 := rfl
  exact k _ (by omega) (by omega)

def lag (a : Cursor) := distance a/2

def left (a : Cursor) := decide (distance a%2=1)

def contact (L : Film) (a : Cursor) :=
  view (L a.time) (lag a) (rail (-2) (lag a))

theorem test (f : Aligned p L a s) (k : Nat) :
    signal (lag a) (left a) (sample (lag a) (left a) (contact L a)
      (budget (data p).length k)) ↔ blank (L (a.time+k)) a.ray=true := by
  have u := f.high.1
  have e : 0<distance a := by unfold distance;omega
  have v : -2-↑(distance a)=a.ray := by unfold distance;omega
  rw [contact,shifted,ForwardDuet.scene f,lag,left,count e,side,
    silent e (by rw [f.future];exact third p _),v]
  constructor
  · exact And.right
  intro h
  refine ⟨?_,h⟩
  by_cases y : budget (data p).length k≤distance a/2
  · rw [ForwardDuet.soon f y] at h;contradiction
  omega

end Rule30.ForwardLocal
