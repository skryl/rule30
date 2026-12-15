import Rule30.CompassGrowthCounterRaceReboundCounter

/-!
A one-site alternative at any successful outward test. The
same reader at the same site now sees an exhausted Y. It
retains every X credit. The edited wave can serve as input
to arbitrarily many further passes without another edit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Stop (detector)

def shorter (r : Record) (t i : Nat) : Record :=
  ⟨scan i,debit i i,out i,cut (r.rowAt (t+scan i)) i⟩

def altered (r : Record) (t i u : Nat) :=
  if u<t+scan i then r.rowAt u else (shorter r t i).rowAt (u-t)

def First (r : Nat → Row) (s t : Nat) :=
  detector.fires (r t) ∧ ∀u,s≤u → u<t → ¬detector.fires (r u)

variable {r : Record} {t m i : Nat}

theorem DebitAt.original (v : DebitAt r t m i) :
    First r.rowAt r.epoch (t+limit m) := by
  have l := v.paid
  have s := v.seen.started
  have b : scan i≤limit m := by unfold scan limit;omega
  obtain ⟨a,g⟩ := v.wave.alarm b
  refine ⟨?_,?_⟩
  · rw [show t+limit m=t+scan i+(limit m-scan i) by omega,Record.later s]
    exact a
  intro u c d
  by_cases e : u<t+scan i
  · exact v.seen.prior (u-r.epoch) (by omega)
  rw [show u=t+scan i+(u-(t+scan i)) by omega,Record.later s]
  exact g _ (by omega)

theorem DebitAt.changed (v : DebitAt r t m i) (l : i<m) :
    DebitAt (shorter r t i) 0 i i := by
  have h := v.wave.cut l
  have e : (shorter r t i).rowAt (0+scan i)=cut (r.rowAt (t+scan i)) i := by
    simp [Record.rowAt,shorter,run]
  refine ⟨v.active,Nat.le_refl _,⟨?_,⟨0,rfl⟩,?_,?_,?_⟩,by rw [e];exact h⟩
  · simp [shorter]
  · simp [Record.see,shorter,watch]
  · rw [e]
    exact .debit v.active (Nat.le_refl _) h
  simp [shorter]

theorem DebitAt.retimed (v : DebitAt r t m i) (l : i<m) :
    First (altered r t i) r.epoch (t+limit i) := by
  obtain ⟨g,b⟩ := (v.changed l).original
  rw [Nat.zero_add] at g b
  have e : scan i≤limit i := by unfold scan limit;omega
  constructor
  · rw [altered,if_neg (by omega),Nat.add_sub_cancel_left]
    exact g
  intro u h a
  rw [altered]
  split
  · exact v.seen.prior _ (by omega)
  exact b _ (by dsimp [shorter];omega) (by omega)

structure Switch (z w : Row) (i : Nat) : Prop where
  old : z (pin i)=false
  new : w (pin i)=true
  only : ∀j,j≠pin i → w j=z j
  written : step z (pin i+1)=true
  canceled : step w (pin i+1)=false
  choice : (issue (.debit (digit i)) (out i) z).pc≠.back
  reverse : (issue (.debit (digit i)) (out i) w).pc=.back

theorem DebitAt.switch (v : DebitAt r t m i) (l : i<m) :
    Switch (r.rowAt (t+scan i)) (shorter r t i).row i := by
  have h := v.wave.test v.paid
  rw [decide_eq_false (Nat.ne_of_lt l)] at h
  obtain ⟨a,b⟩ := v.wave.paid l
  refine ⟨h,by simp [shorter,cut,Growth.replace],fun _ e => if_neg e,a,b true,?_,?_⟩
  · simp [issue,outPin,h]
    split <;> simp
  simp [issue,outPin,shorter,cut,Growth.replace,ticket]

theorem DebitAt.reuse (v : DebitAt r t m i) (l : i<m) :
    let q := shorter r t i
    r.see (t+scan i)=q.see (scan i) ∧
    Switch (r.rowAt (t+scan i)) q.row i ∧
    simulation.Rel (debit i i) q.row ∧
    (∀j,j≤i/3 → BackAt q 0 i j) ∧ Pass q (Rebound.next i) (i/3) ∧
    Seen q (limit i) (halt 0) 0 ∧ First (altered r t i) r.epoch (t+limit i) := by
  have a := v.changed l
  have g := a.smaller
  rw [Nat.zero_add] at g
  refine ⟨?_,v.switch l,⟨out i,.debit v.active (Nat.le_refl _) (v.wave.cut l)⟩,
    fun _ => a.returns,g,?_,v.retimed l⟩
  · rw [v.seen.station]
    simp [Record.see,shorter,watch,debit]
  have e := g.ends
  rwa [show Rebound.next i+limit (i/3)=limit i by unfold Rebound.next limit;omega] at e

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
