import Rule30.CompassShuttleTrial

/-!
On the moving Queue and Ring carriers, sampling just one ray for a
prescribed interval tests the entire clear band and the contact bit.
Every sample here is from the ordinary orbit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Timed
open Ruler (frame)
open Queue (Panel)

theorem stable (x : Row) (r : Int) (t : Nat) :
    frame x (t+1) r=frame x t r ↔
    frame x t (r+1)=false ∧ frame x t (r+2)=false := by
  rw [Ruler.add]
  generalize frame x t=y
  rw [frame,run,run,step,show r+↑(1:Nat)-1=r by omega,
    show r+↑(1:Nat)+1=r+2 by omega,Int.natCast_one]
  cases a : y r <;> cases b : y (r+1) <;> cases c : y (r+2) <;> decide

theorem silence {x : Row} {r : Int} {b : Bool} {d : Nat}
    (h : ∀ t≤d, frame x t r=b) :
    ∀ i, r<i → i≤r+2*↑d → x i=false := by
  induction d generalizing r b with
  | zero => intro i lo hi;omega
  | succ d ih =>
    have a (t : Nat) (ht : t≤d) :=
      (stable x r t).mp ((h (t+1) (by omega)).trans (h t (by omega)).symm)
    have e := a 0 (by omega)
    rw [Ruler.origin] at e
    intro i lo hi
    by_cases u : i=r+1
    · rw [u,e.1]
    by_cases v : i=r+2
    · rw [v,e.2]
    exact ih (fun t ht => (a t ht).2) i (by omega) (by omega)

def span (q : Panel) (r : Nat) := (q.distance r-1)/2

def flash (q : Panel) (r : Nat) (x : Row) :=
  (List.range (span q r+1)).all fun t => frame x t (q.tap r)

theorem sight {q : Panel} {x : Row} (p : q.clear 0 x=true) (r : Nat) :
    flash q r x=true ↔ q.touch x r := by
  obtain ⟨a,e⟩ := (q.blank _ _).mp p
  obtain ⟨b,u,_⟩ := q.geometry r
  rw [flash,List.all_eq_true,Queue.Panel.touch,q.blank]
  simp only [List.mem_range,Nat.lt_succ_iff]
  constructor
  · intro h
    have v := h 0 (by omega)
    rw [Ruler.origin] at v
    refine ⟨⟨a,?_⟩,v⟩
    intro i lo hi
    by_cases z : i=q.source-1
    · have g := (q.geometry 0).2.1
      have l : 3≤q.distance 0 := by
        have : 5≤q.e.distance (q.i+0) := (q.deeper 0).room
        unfold Tally.Board.distance
        omega
      exact e i (by omega) hi
    exact silence h i lo (by unfold span;omega)
  rintro ⟨⟨_,h⟩,v⟩ t ht
  by_cases z : t=0
  · rw [z,Ruler.origin,v]
  unfold span at ht
  rw [frame,HeadBoundary.clear (by omega) (fun i lo hi => h i lo (by omega)),
    h (q.tap r+2*↑t) (by omega) (by omega),v]
  rfl

theorem drop {q : Panel} {x : Row} {r : Nat} (p : q.touch x r) :
    frame x (span q r+1) (q.tap r)=false := by
  obtain ⟨a,e⟩ := (q.blank _ _).mp p.1
  obtain ⟨b,u,_⟩ := q.geometry r
  have z : HeadContact.Clear x q.source (q.distance r) := by
    rw [HeadContact.Clear,u];exact e
  have f := z.complement a b
  rw [HeadContact.write,u,p.2,Bool.not_true,
    show (q.distance r+1)/2=span q r+1 by unfold span;omega] at f
  exact f

theorem promptly (q : Panel) (i : Nat) : span q (i+1)<q.P*(2^i*2) := by
  have e := q.promptly (i+1)
  rw [Nat.pow_succ] at e
  unfold span
  omega

end Rule30.Rotor.Front.Pair.Compass.Timed
