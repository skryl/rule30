import Rule30.CompassGrowthCounterRaceFeedbackFire

/-!
The same boundary that shields a successful comparison becomes
the upper argument of the next one. This lemma only assumes the
two halves at contact, with no constraints beyond the nine sites
of the upper mask.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (Base lit)
open Center.Reverse (word)

variable (p y : Nat)

def Contact (p y : Nat) (z : Row) :=
  (∀ j<6,z j=run (feed p y) (visit p y) j) ∧
    (limit 6).testBit (word z 6 9)=true

def During (p y : Nat) (z : Row) (k : Nat) :=
  (∀ j<6,z j=run (feed p y) (visit p y+k) j) ∧ Packed z (send (phase y)) k

theorem ends {k : Nat} (h : k≤11) :
    run (feed p y) (visit p y+k) 5=drive (send (phase y)) k ∧
    run (feed p y) (visit p y+k) 6=firstBit (send (phase y)) k := by
  have f := trace p y (t:=visit p y+k) (d:=11-k) (by omega) (by unfold finish;omega)
  have a := f (3+k) (by omega)
  have b := f (2+k) (by omega)
  rw [show (19:Int)-↑(11-k:Nat)-↑(3+k:Nat)=5 by omega] at a
  rw [show (19:Int)-↑(11-k:Nat)-↑(2+k:Nat)=6 by omega] at b
  exact ⟨a,b⟩

variable {p y : Nat} {z : Row} {k : Nat}

theorem During.tick (g : During p y z k) (h : k<11) : During p y (step z) (k+1) := by
  have f := ends p y (k:=k) (by omega)
  have q := g.2.step h ((g.1 5 (by decide)).trans f.1)
  refine ⟨?_,q.1⟩
  intro j l
  rw [←Nat.add_assoc,run,step,step,g.1 _ (by omega),g.1 _ l]
  by_cases e : j+1<6
  · rw [g.1 _ e]
  rw [show j=5 by omega,show (5:Int)+1=6 by decide]
  rcases q.2 with a|a
  · rw [g.1 _ (by decide)] at a
    rw [localRule,localRule,a,Bool.true_or,Bool.true_or]
  rw [a,f.2]

theorem Contact.track (g : Contact p y z) (h : k≤11) : During p y (run z k) k := by
  induction k with
  | zero =>
    rw [During,run,Packed,Nat.add_zero,←(by decide +kernel : ∀ b : Bool,limit 6=bank b 0) _]
    exact g
  | succ k ih => exact (ih (by omega)).tick (by omega)

theorem Contact.dark (g : Contact p y z) (h : k≤11) : ¬lit (run z k) := by
  have f := (g.track h).1
  rw [lit,f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)]
  exact darkBefore p y (by unfold finish;omega)

theorem Contact.wall (g : Contact p y z) : Base (run z 11) 6 (color 6) := by
  intro j l
  rw [(g.track (Nat.le_refl _)).1 j l,←finish,complete]
  exact wall_base _ _ l

theorem Contact.renew (g : Contact p y z) (a : send (phase y)=false) : Held (run z 11) 6 := by
  have f := (g.track (Nat.le_refl _)).2
  rw [a] at f
  exact ⟨g.wall,Feedback.renew f⟩

theorem Contact.hot (g : Contact p y z) (a : send (phase y)=true) : Queue.Flare.first z 20 := by
  have f := (g.track (Nat.le_refl _)).2
  rw [a] at f
  have q := fire g.wall (launch f).1 (launch f).2
  refine ⟨?_,?_⟩
  · rw [show 20=11+9 by decide,run_add]
    exact q.1
  intro t l
  by_cases h : t≤11
  · exact g.dark h
  rw [show t=11+(t-11) by omega,run_add]
  exact q.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
