import Rule30.WatchHeadCanalChimeRepair

/-! The same four-bit condition is necessary and sufficient across
two different histories of this write. Correcting a single lost
data bit restores the alarm exactly two heartbeats later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Repair
open Watched.Control.Seven.Edge
open Sound

theorem cast (w : Input) : pins 0 (movie w 170)=w := by
  change pins 0 (chosen w)=w
  simp only [chosen,pins,assign,trial,if_pos rfl,
    if_neg (by decide : site 0+201≠site 0+195),
    if_neg (by decide : site 0+201≠site 0+198),
    if_neg (by decide : site 0+201≠site 0+200),
    if_neg (by decide : site 0+200≠site 0+195),
    if_neg (by decide : site 0+200≠site 0+198),
    if_neg (by decide : site 0+198≠site 0+195)]
  rfl

theorem prior (w : Input) (t : Nat) (l : t<170) : Lower (movie w t) 0 t := by
  rw [movie]
  split
  · have h := ((field 0).1.1 t l).1
    rw [Nat.zero_add] at h
    exact h
  have h := (mid.1.1 (t-138) (by omega)).1
  rwa [show 138+(t-138)=t by omega] at h

theorem unchanged (w : Input) (h : w≠key) (t : Nat) : face (movie w t)=beat t := by
  by_cases s : t<170
  · exact Sound.normal (prior w t s)
  have l (u : Nat) : Lower (run (chosen w) u) 0 (170+u) := by
    induction u with
    | zero => rw [loaded,run];exact lower _ _ _
    | succ u ih => exact ih.next (by simpa using off w h 0 u)
  rw [movie,if_neg (by omega),if_neg s]
  have v := Sound.normal (l (t-170))
  rwa [Nat.add_sub_cancel' (by omega : 170≤t)] at v

set_option maxHeartbeats 10000000 in
theorem contact :
    trace (chosen key) 0 170 1024 ∧ Watched.alarm.fires (run (chosen key) 1024) := by
  have q : inspect (fun _ y => y.testBit 0) 1024 170 (revised key)=true := by decide +kernel
  obtain ⟨a,z,h,v⟩ := inspected q 0
  rw [loaded]
  refine ⟨a,(Watched.alarm_iff _).mpr ⟨?_,?_⟩⟩
  · rw [a.2.current]
    decide +kernel
  rw [v,show (1:Int)=0+1 by rfl,top]
  exact h

theorem delayedBreak :
    (∀t,t<1195 → face (movie key t)=beat t) ∧
    face (movie key 1195)=(false,false,true,false) := by
  constructor
  · intro t l
    by_cases h : t<170
    · exact Sound.normal (prior key t h)
    rw [movie,if_neg (by omega),if_neg h]
    have u : Lower (run (chosen key) (t-170)) 0 (170+(t-170)) := by
      rcases Nat.lt_or_eq_of_le (show t-170≤1024 by omega) with s|s
      · exact (contact.1.1 _ s).1
      rw [s]
      exact contact.1.2
    rw [Nat.add_sub_cancel' (by omega : 170≤t)] at u
    exact Sound.normal u
  change face (Rule30.step (run (chosen key) 1024))=_
  exact Sound.disturbed contact.1.2 contact.2 (by decide)

theorem lostHigh :
    movie key 1182 0=true ∧ movie key 1195 0=false := by
  have project {x : Row} {s : Bool × Bool × Bool × Bool} (h : face x=s) : x 0=s.2.2.2 :=
    congrArg (fun y => y.2.2.2) h
  rw [project (delayedBreak.1 1182 (by decide)),project delayedBreak.2]
  decide +kernel

theorem decision (w : Input) :
    ((∃t,alarmBit.fires (movie w t)) ↔ w=key) ∧
    ((∃t,movie w (t+13) 0≠movie w t 0) ↔ w=key) := by
  by_cases h : w=key
  · subst w
    exact ⟨iff_of_true ⟨1195,(alarmBit_iff _).mpr delayedBreak.2⟩ rfl,
      iff_of_true ⟨1182,by change movie key 1195 0≠_;rw [lostHigh.2,lostHigh.1];decide⟩ rfl⟩
  constructor
  · exact iff_of_false (fun ⟨t,e⟩ => ordinary t ((unchanged w h t).symm.trans ((alarmBit_iff _).mp e))) h
  refine iff_of_false ?_ h
  rintro ⟨t,e⟩
  apply e
  exact congrArg (fun x => x.2.2.2) ((unchanged w h (t+13)).trans
    ((Sound.period t).trans (unchanged w h t).symm))

theorem rays :
    (sender 0 true).tap 1+138=171 ∧ (sender 0 true).tap 4+170=198 ∧
    movie key 170=flip (movie lost 170) 198 := by
  refine ⟨by rw [(input 0 true).1];rfl,by rw [(addresses 0).2.2.1];rfl,?_⟩
  change chosen key=flip (chosen lost) 198
  rw [missing.2,restore]

theorem residue :
    (∀i : Nat, movie key 170 (1+↑i) ≠ run (board 0 true) 170 (1+↑i) ↔
      (0x4031aac45400000000000000000000000000000000000000000 : Nat).testBit i=true) := by
  intro i
  change chosen key (1+↑i)≠_ ↔ _
  rw [loaded,(field 0).2,show site 0=0 by rfl,show (1:Int)=0+1 by rfl,upper,upper,
    show 0x4031aac45400000000000000000000000000000000000000000=revised key ^^^ cap by decide +kernel,
    Nat.testBit_xor]
  cases (revised key).testBit i <;> cases cap.testBit i <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Repair
