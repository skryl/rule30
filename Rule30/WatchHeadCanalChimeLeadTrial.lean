import Rule30.WatchHeadCanalChimeLeadAlarm

/-! One four-cell assignment on the authentic display. All earlier
evolution is common. The detector is sampled at every tick with
no reset at the intervention or at the end of the prepared strip. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Watched.Control.Seven.Edge
open Sound

variable (xs : List Letter) (w : Input)

def history :=
  splice (physical xs true) (stage xs+170) (trialRow (depth (stage xs)) w)

theorem shared (i : Nat) (h : i<visible xs true (count xs+1)) :
    history xs w i=run (physical xs true) i := by
  rw [displayTime] at h
  exact if_pos h

theorem replaced :
    let t := visible xs true (count xs+1)
    let y := run (physical xs true) t
    view xs true t (history xs w t)=w ∧ history xs w t=assign (depth (stage xs)) w y := by
  dsimp only
  rw [displayTime,display,history,splice,if_neg (by omega),Nat.sub_self,run]
  exact ⟨literal _ _,by rw [trialRow,run_add,arrived]⟩

theorem natural : history xs key=run (physical xs true) := by
  funext t
  rw [history,splice,Chime.natural,←arrived xs true,←run_add,←run_add]
  split
  · rfl
  rename_i h
  rw [←Nat.add_assoc,Nat.add_sub_cancel' (by omega : stage xs+170≤t)]

theorem after (i : Nat) :
    history xs w (stage xs+i)=Chime.history (depth (stage xs)) w i := by
  rw [history,Chime.history,splice,splice]
  by_cases l : i<170
  · rw [if_pos l,if_pos (by omega),run_add,arrived]
  rw [if_neg l,if_neg (by omega),show stage xs+i-(stage xs+170)=i-170 by omega]

theorem phaseEq (i : Nat) : beat (i+depth (stage xs))=beat (stage xs+i) := by
  rw [show i+depth (stage xs)=stage xs+i+13 by unfold depth;omega,Sound.period]

theorem intact (h : w≠key) (t : Nat) : face (history xs w t)=beat t := by
  by_cases g : t<stage xs
  · rw [shared _ _ _ (by rw [displayTime];omega)]
    exact ordinary xs true _ (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  rw [after,Chime.intact _ _ h,phaseEq]

theorem decision :
    ((∃t,alarmBit.fires (history xs w t)) ↔ w=key) ∧
    ((∃t,history xs w (t+13) 0≠history xs w t 0) ↔ w=key) := by
  by_cases h : w=key
  · rw [h,natural]
    exact ⟨iff_of_true ⟨_,(broken xs).first.1⟩ rfl,iff_of_true (broken xs).failed rfl⟩
  have a (t : Nat) := intact xs w h t
  refine ⟨iff_of_false ?_ h,iff_of_false ?_ h⟩
  · rintro ⟨t,p⟩
    exact Sound.ordinary t ((a t).symm.trans ((alarmBit_iff _).mp p))
  rintro ⟨t,p⟩
  exact p (congrArg (fun x => x.2.2.2) ((a _).trans ((Sound.period t).trans (a t).symm)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
