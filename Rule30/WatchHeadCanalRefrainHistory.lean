import Rule30.WatchHeadCanalRefrainContacts

import Rule30.WatchHeadCanalRefrainRun
import Rule30.WatchHeadCanalRefrainVeto
import Rule30.WatchHeadCanalRefrainEarly

/-! The period-13 clock is observed at a fixed site, through and
across each one-off diagnostic intervention, with no time gate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Watched.Control.Seven.Edge
open Sound
open Chime (Input key)

theorem sound : Break (place 0 true) 1573116 :=
  Sound.failure (bed.bottom 0 _) (first 0) (by decide) (by decide)

theorem samples :
    Port.Clear (place 0 true) 121007 ∧ Port.sample (place 0 true) 121007=false :=
  Port.necessary ⟨bed.bottom 0 _,fun i l => (first 0).2 i (by unfold stamp;omega)⟩
    (n:=121007) sound

theorem safeControl : Rings (place 0 false) :=
  Sound.quiet (bed.bottom 0 _) (silent 0)

theorem ordinary (n : Nat) : history n key=run (place n true) := by
  funext t
  rw [history,Chime.splice,natural]
  split
  · rfl
  rename_i h
  rw [←run_add,Nat.add_sub_cancel' (by omega : 2878≤t)]

private theorem steady {k : Nat} {y : Row} (l : k≤2878)
    (g : ∀i≤(0:Int),y i=run (place 0 true) k i) (q : ¬Watched.alarm.eventually y)
    (t : Nat) : face (Chime.splice (place 0 true) k y t)=beat t := by
  have p : Sound.Quiet (place 0 true) k :=
    fun i h => (first 0).2 i (by unfold stamp;omega)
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
    have v : Sound.Quiet (place 0 true) t := fun i l => p i (by omega)
    exact v.lower (bed.bottom 0 _)
  rename_i h
  simpa only [Nat.add_sub_cancel' (by omega : k≤t)] using f (t-k)

theorem intact (w : Input) (h : w≠key) (t : Nat) : face (history 0 w t)=beat t := by
  refine steady (Nat.le_refl _) ?_ (veto 0 w h) t
  intro i v
  have q := (coordinates 0).2.1
  unfold site at q
  apply untouched <;> unfold loc <;> omega

theorem early (k j : Nat)
    (e : (k=170 ∧ (j=30 ∨ j=29 ∨ j=27 ∨ j=24)) ∨ (k=182 ∧ (j=29 ∨ j=27 ∨ j=24)))
    (t : Nat) : face (Chime.splice (place 0 true) k (cut 0 k j) t)=beat t := by
  refine steady (by omega) ?_ ?_ t
  · intro i l
    have q := (coordinates 0).2.1
    unfold site at q
    rw [cut,flip,trial,if_neg (by omega)]
  rcases e with ⟨rfl,rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩
  · exact cut170_30_silent 0
  · exact cut170_29_silent 0
  · exact cut170_27_silent 0
  · exact cut170_24_silent 0
  · exact cut182_29_silent 0
  · exact cut182_27_silent 0
  exact cut182_24_silent 0

theorem decision (w : Input) :
    ((∃t,alarmBit.fires (history 0 w t)) ↔ w=key) ∧
    ((∃t,history 0 w (t+13) 0≠history 0 w t 0) ↔ w=key) := by
  by_cases h : w=key
  · rw [h,ordinary]
    exact ⟨iff_of_true ⟨_,sound.first.1⟩ rfl,iff_of_true sound.failed rfl⟩
  constructor
  · refine iff_of_false ?_ h
    rintro ⟨t,g⟩
    exact Sound.ordinary _ ((intact w h t).symm.trans ((alarmBit_iff _).mp g))
  refine iff_of_false ?_ h
  rintro ⟨t,g⟩
  exact g (congrArg (fun x => x.2.2.2)
    ((intact w h _).trans ((Sound.period _).trans (intact w h t).symm)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
