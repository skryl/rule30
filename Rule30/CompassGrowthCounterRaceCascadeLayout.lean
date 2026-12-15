import Rule30.CompassGrowthCounterRaceCascadeCut

/-!
The lower field is assembled backwards, one independently timed
probe at a time. It includes all probes even if a much earlier
one will halt. Each seam has 40 cells below the stationary origin.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
open Queue.Flare (Base bit)

def gap (p s n : Nat) := finish p n-s
def reference (p s n : Nat) := run (feed p n) s

def layout (p : Nat) : Nat → List Nat → Row
  | s, [] => run ether s
  | s, n::ns => load (reference p s n) (gap p s n) (layout p (finish p n) ns)

def span (p : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | s, n::ns => gap p s n + span p (finish p n) ns

def Spaced (p : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | s, n::ns => s+45≤visit p n ∧ Spaced p (finish p n) ns

def Ready (p s : Nat) (v : List Nat) (z : Row) := Low z (layout p s v) ∧ Stamp s z
def model (p s n : Nat) (z : Row) : Row := fun j => if j<6 then reference p s n j else z j

variable {p s n : Nat} {ns : List Nat} {z : Row}

theorem gap_end (h : s≤visit p n) : s+gap p s n=finish p n := by
  unfold gap finish;omega

theorem reference_end (h : s≤visit p n) : run (reference p s n) (gap p s n)=target (send (phase n)) := by
  rw [reference,←run_add,gap_end h,complete]

theorem reference_under (h : s≤visit p n) {j : Int} (l : j<6) :
    run (reference p s n) (gap p s n) j=run ether (finish p n) j := by
  rw [reference_end h,Feedback.low _ l,wall,periodic]
  apply Queue.Flare.same
  unfold finish visit base
  omega

theorem clear_seam (g : Spaced p s ns) {j : Int} (l : -40<j) :
    layout p s ns j=run ether s j := by
  cases ns with
  | nil => rw [layout]
  | cons n ns =>
    rw [Spaced] at g
    have f := (pull (reference p s n) (gap p s n) (layout p (finish p n) ns)).2
      0 (Nat.zero_le _) j (by omega)
    rw [run,run,reference,behind _ _ (by unfold ray;omega)] at f
    rw [layout];exact f

theorem Ready.ideal (a : Ready p s (n::ns) z) : Ideal p s n (model p s n z) := by
  constructor
  · intro j h
    rw [model,if_pos h,reference]
  rw [Stamp,Center.words_equal (x:=model p s n z) (y:=z) (b:=6)
    (fun i _ => by rw [model,if_neg (by omega)])]
  exact a.2

theorem Ready.mount (a : Ready p s (n::ns) z) (h : s≤visit p n) :
    Mount (reference p s n) (layout p (finish p n) ns) (model p s n z) z (gap p s n) := by
  refine ⟨a.1,?_,?_⟩
  · intro j l
    rw [model,if_neg (by omega)]
  intro k l
  rw [reference,←run_add]
  exact a.ideal.through h (by have := gap_end h;omega)

theorem Ready.tail (a : Ready p s (n::ns) z) (h : s≤visit p n)
    (q : Spaced p (finish p n) ns) (e : send (phase n)=false) :
    Ready p (finish p n) ns (run z (gap p s n)) := by
  have m := a.mount h
  constructor
  · apply m.endLow
    intro j l u
    rw [clear_seam q l,reference_under h u]
  rw [m.sameStamp (Nat.le_refl _) _,Stamp,show finish p n%11=6 by unfold finish visit base;omega]
  have f := (a.ideal.contact h).renew e
  rw [←run_add,show visit p n-s+11=gap p s n by unfold gap finish;omega] at f
  exact f.2

theorem Ready.empty (a : Ready p s [] z) : Held z (s%11) := by
  refine ⟨?_,a.2⟩
  intro j h
  rw [a.1 _ h,layout]
  exact background s _ h

theorem exterior (g : Spaced p s ns) :
    Base (layout p s ns) (6-32*↑(span p s ns)) (18+39*↑s-32*↑(span p s ns)) := by
  induction ns generalizing s with
  | nil =>
    rw [layout,span]
    intro j _
    rw [periodic]
    congr 1;omega
  | cons n ns ih =>
    rw [Spaced] at g
    have f := ih g.2
    have b : Base (run (layout p s (n::ns)) (gap p s n))
        (6-32*↑(span p (finish p n) ns)) (18+39*↑(finish p n)-32*↑(span p (finish p n) ns)) := by
      intro j l
      rw [layout,(pull _ _ _).1,splice]
      split
      · exact f _ l
      rw [reference_under (by omega) (by omega),periodic]
      congr 1;omega
    have w := Queue.Flare.Back.past b
    rw [span,show (6:Int)-32*↑(gap p s n+span p (finish p n) ns)=
        6-32*↑(span p (finish p n) ns)-32*↑(gap p s n) by omega]
    exact w.phase (by have := gap_end (p:=p) (s:=s) (n:=n) (by omega);omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
