import Rule30.CompassGrowthCounterRaceFeedbackSplice

/-!
The collision at meet P leaves the second probe intact. Above
the probe the retained phase remains the actual earlier equality
marker. The detector is silent up to contact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (bit lit)
open Stop (detector)
open Center.Reverse (word short)

variable (p y : Nat)

theorem after {t : Nat} (l : meet p≤t) :
    Held (run (Cancel.seed p p) t) (t%11) := by
  have f := caught p (t-meet p)
  rw [observed,←run_add,Nat.add_sub_of_le l,
    show (3+(t-meet p))%11=t%11 by unfold meet base at *;omega] at f
  exact f

theorem together {t : Nat} (l : meet p≤t) (u : t≤visit p y) {j : Int} (a : j<6) :
    run (board p p y) t j=run (feed p y) t j := by
  induction t generalizing j with
  | zero => unfold meet at l;omega
  | succ t ih =>
    by_cases e : t+1=meet p
    · rw [e,initial _ _ (Nat.le_refl _) a,lowerAt _ _ a]
    have g : meet p≤t := by omega
    by_cases h : ray p y+↑(t+1:Nat)<j
    · rw [separate p _ _ _ h,behind _ _ h,(after p l).1 _ a,periodic]
      apply Queue.Flare.same
      unfold color
      omega
    rw [run,run,step,step,ih g (by omega) (by omega),ih g (by omega) a]
    by_cases d : j+1<6
    · rw [ih g (by omega) d]
    have q : j=5 := by omega
    have m : t+1=visit p y := by unfold ray at h;omega
    have f : run (feed p y) t j=true := by
      rw [behind _ _ (by unfold ray;omega),periodic,
        Queue.Flare.same (j:=212) (by unfold visit base at m;omega)]
      decide +kernel
    rw [localRule,localRule,f,Bool.true_or,Bool.true_or]

theorem maskAt {i : Nat} (q : i≤y) :
    (limit 6).testBit (word (run (board p p y) (visit p i)) 6 9)=true := by
  have f := after p (t:=visit p i) (by unfold meet visit;omega)
  rw [show visit p i%11=6 by unfold visit base;omega] at f
  have e := Center.words_equal (x:=run (board p p y) (visit p i))
    (y:=run (Cancel.seed p p) (visit p i)) (a:=6) (b:=6) (n:=9)
    (fun j _ => separate _ _ _ _ (by unfold ray visit;omega))
  rw [e];exact f.2

theorem atProbe : Contact p y (run (board p p y) (visit p y)) :=
  ⟨fun _ a => together _ _ (by unfold meet visit;omega) (Nat.le_refl _) a,maskAt _ _ (Nat.le_refl _)⟩

theorem clear (t : Nat) (h : t<visit p y) : ¬lit (run (board p p y) t) := by
  by_cases e : t≤meet p
  · intro f
    exact safe e e ((obscured _ _ _ (by omega)).mp f)
  have m (j : Int) (a : j<6) := together p y (t:=t) (by omega) (by omega) a
  rw [lit,m _ (by decide),m _ (by decide),m _ (by decide),m _ (by decide)]
  exact darkBefore p y (by unfold finish;omega)

theorem hot (q : send (phase y)=true) : Queue.Flare.first (board p p y) (visit p y+20) :=
  Queue.Flare.first.shift ((atProbe p y).hot q) (clear p y)

theorem renewed (q : send (phase y)=false) : Held (run (board p p y) (finish p y)) 6 := by
  rw [finish,run_add];exact (atProbe p y).renew q

theorem cold (q : send (phase y)=false) : ¬detector.eventually (board p p y) := by
  rintro ⟨t,f⟩
  rw [Stop.fires] at f
  by_cases a : t<visit p y
  · exact clear _ _ _ a f
  by_cases b : t≤finish p y
  · rw [←Nat.add_sub_of_le (Nat.le_of_not_gt a),run_add] at f
    exact (atProbe p y).dark (by unfold finish at b;omega) f
  rw [←Nat.add_sub_of_le (Nat.le_of_not_ge b),run_add] at f
  exact (heldAfter (renewed _ _ q) (by decide) _).1.quiet (by decide) (by unfold color;omega) f

theorem verdict (p x y : Nat) :
    detector.eventually (board p x y) ↔ x≠p ∨ send (phase y)=true := by
  by_cases h : x=p
  · subst x
    cases e : send (phase y)
    · simp [cold p y e]
    simp [show detector.eventually (board p p y) from ⟨_,(Stop.fires _).mpr (hot p y e).1⟩]
  rw [iff_true_intro (Or.inl h),iff_true]
  rcases Nat.lt_or_gt_of_ne h with l|l
  · exact ⟨_,(Stop.fires _).mpr (missLow l).1⟩
  exact ⟨_,(Stop.fires _).mpr (missHigh l).1⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
