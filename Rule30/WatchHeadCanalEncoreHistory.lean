import Rule30.WatchHeadCanalEncoreContacts

import Rule30.WatchHeadCanalEncoreRun
import Rule30.WatchHeadCanalEncoreVeto
import Rule30.WatchHeadCanalEncoreEarly

/-! The period-13 clock is observed at a fixed site, through and
across each one-off diagnostic intervention, with no time gate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Watched.Control.Seven.Edge
open Sound
open Chime (Input key)

variable (m : Bool)

theorem sound : Break (place 0 m true) 3333225 :=
  Sound.failure (bed.bottom 0 _) (first 0 m) (by decide) (by decide)

theorem samples :
    Port.Clear (place 0 m true) 256400 ∧ Port.sample (place 0 m true) 256400=false :=
  Port.necessary ⟨bed.bottom 0 _,fun i l => (first 0 m).2 i (by unfold stamp;omega)⟩
    (n:=256400) (sound m)

theorem safeControl : Rings (place 0 m false) :=
  Sound.quiet (bed.bottom 0 _) (silent 0 m)

theorem ordinary : history 0 m true key=run (place 0 m true) := by
  funext t
  rw [history,Chime.splice,natural]
  split
  · rfl
  rename_i h
  rw [←run_add,Nat.add_sub_cancel' (by omega : 5774≤t)]

private theorem steady (a : Bool) {k : Nat} {y : Row} (l : k≤5774)
    (g : ∀i≤(0:Int),y i=run (place 0 m a) k i) (q : ¬Watched.alarm.eventually y)
    (t : Nat) : face (Chime.splice (place 0 m a) k y t)=beat t := by
  have p : Sound.Quiet (place 0 m a) k :=
    by
      cases a
      · exact fun i _ e => silent 0 m ⟨i,e⟩
      exact fun i h => (first 0 m).2 i (by unfold stamp;omega)
  have f (i : Nat) : Lower (run y i) 0 (k+i) := by
    induction i with
    | zero =>
      intro j
      rw [run,g _ (by omega)]
      exact (p.lower (bed.bottom 0 _)) j
    | succ i ih => exact ih.next (mt (Canal.atZero _).mpr (fun h => q ⟨i,h⟩))
  apply Sound.normal
  rw [Chime.splice]
  split
  · rename_i h
    have v : Sound.Quiet (place 0 m a) t := fun i l => p i (by omega)
    exact v.lower (bed.bottom 0 _)
  rename_i h
  simpa only [Nat.add_sub_cancel' (by omega : k≤t)] using f (t-k)

theorem intact (w : Input) (h : w≠key) (t : Nat) :
    face (history 0 m true w t)=beat t := by
  refine steady m true (Nat.le_refl _) ?_ (veto 0 m w h) t
  intro i v
  have q := (coordinates 0).2.1
  unfold site at q
  apply untouched <;> unfold loc <;> omega

theorem spurious (t : Nat) : face (history 0 m false key t)=beat t := by
  refine steady m false (Nat.le_refl _) ?_ (forged 0 m) t
  intro i v
  have q := (coordinates 0).2.1
  unfold site at q
  apply untouched <;> unfold loc <;> omega

theorem early (a : Bool) (k j : Nat)
    (e : (k=18 ∧ j=29) ∨ (a=true ∧ k=382 ∧ j=23))
    (t : Nat) : face (Chime.splice (place 0 m a) k (cut 0 m a k j) t)=beat t := by
  refine steady m a (by omega) ?_ ?_ t
  · intro i l
    have q := (coordinates 0).2.1
    unfold site at q
    rw [cut,flip,trial,if_neg (by omega)]
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · cases m <;> cases a
    · exact solidOffCut18_silent 0
    · exact solidOnCut18_silent 0
    · exact missOffCut18_silent 0
    exact missOnCut18_silent 0
  cases m
  · exact solidOnCut382_silent 0
  exact missOnCut382_silent 0

theorem decision (w : Input) :
    ((∃t,alarmBit.fires (history 0 m true w t)) ↔ w=key) ∧
    ((∃t,history 0 m true w (t+13) 0≠history 0 m true w t 0) ↔ w=key) := by
  by_cases h : w=key
  · rw [h,ordinary]
    exact ⟨iff_of_true ⟨_,(sound m).first.1⟩ rfl,iff_of_true (sound m).failed rfl⟩
  constructor
  · refine iff_of_false ?_ h
    rintro ⟨t,g⟩
    exact Sound.ordinary _ ((intact m w h t).symm.trans ((alarmBit_iff _).mp g))
  refine iff_of_false ?_ h
  rintro ⟨t,g⟩
  exact g (congrArg (fun x => x.2.2.2)
    ((intact m w h _).trans ((Sound.period _).trans (intact m w h t).symm)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
