import Rule30.CompassGrowthCounterRaceSumCycle

/-!
Every individual digit in both families is cold under the
previous division table. Only the repeated arithmetic updates
make the final 5 produce a first report. Ending instead at 2
gives silence forever after the same number of corrections.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
open Stop (detector)

variable {p s m y k x : Nat} {r : Option (Fin 13)} {z : Row}

theorem Live.ring (a : Live p s m y r z) (h : hit (phase y)=true) :
    Queue.Flare.first z (visit p (m+y)+20) := by
  have f := a.stage.roomFor a.stage.bound
  have hot := a.stage.ready.hot (by omega) ((flag a.stage.room.1 y).trans h)
  rw [show visit p (m+y)+20=s+(visit p (m+y)-s+20) by omega]
  exact Queue.Flare.first.shift hot fun t l b => a.dark t l ((Stop.fires _).mpr b)

theorem Live.silent (a : Live p s m y r z) (h : y/13=0) (q : hit (phase y)=false) :
    ¬detector.eventually z := by
  rintro ⟨t,d⟩
  by_cases l : t<s
  · exact a.dark _ l d
  by_cases e : t≤finish p (m+y)
  · exact a.toPass.safe (by omega) e d
  exact (a.toPass.stable h q (by omega : finish p (m+y)≤t)).1.quiet (by decide)
    (by unfold color;omega) ((Stop.fires _).mp d)

theorem prior {d : Nat} (l : d<13) (e : hit (phase d)=false) (g : ¬Bad y) :
    ¬Bad (d+13*y) := by
  rw [bad,show phase (d+13*y)=phase d by apply Fin.ext;dsimp [phase];omega,
    e,show (d+13*y)/13=y by omega]
  simp [g]

theorem oldSilent (k : Nat) (h : x=0 ∨ x=5) : ¬Bad (family x k) := by
  apply prior (by decide : 2<13) (by decide +kernel)
  induction k with
  | zero =>
    rw [pairs]
    rcases h with rfl|rfl
    · exact zero_good
    exact prior (y:=0) (by decide : 5<13) (by decide +kernel) zero_good
  | succ k ih =>
    rw [pairs]
    apply prior (by decide : 4<13) (by decide +kernel)
    exact prior (by decide : 9<13) (by decide +kernel) ih

def seed (p y : Nat) := (Cascade.code p plan).row (Growth.input p y)

theorem launched_live (p y : Nat) : Live p (meet p) 2 y none (seed p y) := by
  rw [seed,encoded _ _ _ _ (planned p y)]
  exact initial p y

theorem unbounded (p k : Nat) :
    let a := seed p (family 5 k)
    let b := seed p (family 0 k)
    ∃ m n,2+78*k≤m ∧ 2+78*k≤n ∧ Cycles p a k 2 m ∧ Cycles p b k 2 n ∧
      Return p a m 67 false 2 ∧ Queue.Flare.first a (visit p (m+176)+20) ∧
      ¬detector.eventually b ∧ ¬Bad (family 5 k) ∧ ¬Bad (family 0 k) := by
  obtain ⟨_,m,_,up,u,h⟩ := through (launched_live p (family 5 k))
  obtain ⟨_,n,_,down,v,q⟩ := through (launched_live p (family 0 k))
  have f := h.next (by decide +kernel) (by decide +kernel)
  have b := returned h (by decide +kernel) (by decide +kernel)
  refine ⟨m,n,u,v,up,down,b,?_,q.silent (by decide +kernel) (by decide +kernel),
    oldSilent _ (.inr rfl),oldSilent _ (.inl rfl)⟩
  have g := f.ring (by decide +kernel)
  rw [advance,show jump (m+family 5 0) (family 5 0/13)=m+176 by
    change m+67+14*5+39=m+176;omega] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
