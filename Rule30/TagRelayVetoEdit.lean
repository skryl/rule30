import Rule30.TagRelayVetoAlarm
import Rule30.TagRelayHeadStreamEdit

/-! The edited row immediately resumes ordinary Rule 30. A single
pin assignment suffices to change the live input or the stored report.
Includes all temporal words which straddle the edit. -/
namespace Rule30.TagRelay.Veto
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass.Siren (after)
open QueueVeto
open Head (triple edited)
open Head.Stream (column launch)

structure Change (x : Row) (r s : Nat) (a b : Bool) (k : Nat) (v c d : Bool) : Prop where
  start : Loaded x r s a b
  bridge : Radix.Station.Ready (run (Stock.latch x k v) 2550) (program r s) (k+1)
    (reg r s c d (k+1))

def track (r s : Nat) (a b c d : Bool) (k m : Nat) :=
  if m≤k then reg r s a b m else reg r s c d m

def pulse (r s : Nat) (a b c d : Bool) (k t : Nat) :=
  ∃m,t=anchor m ∧ trial r s<m ∧ (if m≤k then alert a b else alert c d)=true

variable {x : Row} {r s k m : Nat} {a b c d v : Bool}

theorem Change.stage (g : Change x r s a b k v c d) (m : Nat) :
    Radix.Station.Ready (edited x k v (period*m)) (program r s) m (track r s a b c d k m) := by
  induction m with
  | zero =>
    rw [track,if_pos (by omega),edited,Stock.edit,if_pos (by unfold period;omega)]
    exact g.start.turn _
  | succ m ih =>
    rcases Nat.lt_trichotomy m k with l|rfl|l
    · rw [track,if_pos (by omega),edited,Stock.edit,if_pos (by unfold period;omega)]
      exact g.start.turn _
    · rw [track,if_neg (by omega),edited,show period*(m+1)=period*m+66987+2550 by unfold period;omega,
        Stock.edit.after]
      exact g.bridge
    rw [track,if_neg (by omega)] at ih
    rw [track,if_neg (by omega),←(trace _ _ _ _ _).2,Nat.mul_succ,edited,
      Stock.edit.post _ _ (by unfold period;omega)]
    exact ih.advance

theorem Change.cover (g : Change x r s a b k v c d) :
    Permit.Cover (edited x k v) (track r s a b c d k) where
  hears m u l := by
    have e := (g.stage m).round.signal.free.hears (t:=u) (by unfold rail;omega)
    rw [Home.start,Fir.view_run,Fir.view,←run_add] at e
    rw [anchor,Nat.add_assoc,column _ _ _ _ _ (by omega)]
    exact e
  blank m := by rw [column _ _ _ _ _ (by decide)];exact (g.stage m).round.blank
  shows m l := by
    have a := (g.stage m).round
    rw [l] at a
    rw [Head.Stream.launch]
    exact a.shows

theorem Change.temporal (g : Change x r s a b k v c d) (t : Nat) :
    Permit.heard (edited x k v) t ↔ pulse r s a b c d k t := by
  rw [g.cover.vertical]
  apply exists_congr
  intro n
  rw [track]
  split <;> rw [flagged]

theorem Change.spatial (g : Change x r s a b k v c d) (t : Nat) :
    detector.fires (edited x k v t) ↔ pulse r s a b c d k t := by
  refine ⟨?_,fun h => g.cover.fires ((g.temporal _).mpr h)⟩
  intro h
  by_cases e : t<period*k+66987
  · rw [edited,Stock.edit,if_pos e] at h
    obtain ⟨m,rfl,l,u⟩ := (g.start.spatial _).mp h
    exact ⟨m,rfl,l,by rw [if_pos (by unfold anchor period at e;omega)];exact u⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [edited,Stock.edit.after] at h
  apply (g.temporal _).mp
  intro m l
  rw [Nat.add_assoc,edited,Stock.edit.after]
  exact confirmed h m l

theorem Change.revised (g : Change x r s a b k v c d) (l : k≤trial r s) (t : Nat) :
    (detector.fires (edited x k v t) ↔ hit r s c d t) ∧
    (Permit.heard (edited x k v) t ↔ hit r s c d t) := by
  have h : pulse r s a b c d k t ↔ hit r s c d t := by
    apply exists_congr
    intro n
    by_cases h : n≤k
    · simp [show ¬trial r s<n by omega]
    rw [if_neg h]
  exact ⟨(g.spatial t).trans h,(g.temporal t).trans h⟩

theorem Change.future (g : Change x r s a b k v c d) (l : k<m) :
    edited x k v (period*m+66987) 1184=head (after (beginAt r s c d) m) := by
  have h := (g.stage m).round
  rw [track,if_neg (by omega)] at h
  rw [edited,Stock.edit.post _ _ (by unfold period;omega),←(trace _ _ _ _ _).1]
  exact (gate r s m).pin h

theorem Loaded.first (g : Loaded x r s a b) (v : Bool) :
    Change x r s a b (place r) v v b := by
  have e := bounds r s
  have h := (g.turn (place r)).round
  rw [program,gate,if_pos (Or.inl rfl),reg,if_pos (by omega)] at h
  refine ⟨g,?_⟩
  rw [reg,if_neg (by omega),if_pos (by omega),Stock.latch,run_add]
  have u : triple b true v=Hub.shift (triple a b true) v := by cases a <;> cases b <;> cases v <;> rfl
  rw [u]
  exact Toggle.Round.write (i:=triple a b true) (o:=Hub.first)
    (y:=Radix.Station.deck (program r s) (place r+1)) h v

theorem Loaded.second (g : Loaded x r s a b) (v : Bool) :
    Change x r s a b (spare r s) v a v := by
  have e := bounds r s
  have h := (g.turn (spare r s)).round
  rw [program,gate,if_pos (Or.inr rfl),reg,if_neg (by omega),if_pos (by omega)] at h
  refine ⟨g,?_⟩
  rw [reg,if_neg (by omega),if_neg (by omega),if_pos (by unfold trial;omega),Stock.latch,run_add]
  have u : triple true a v=Hub.shift (triple b true a) v := by cases a <;> cases b <;> cases v <;> rfl
  rw [u]
  exact Toggle.Round.write (i:=triple b true a) (o:=Hub.first)
    (y:=Radix.Station.deck (program r s) (spare r s+1)) h v

theorem Loaded.generated (g : Loaded x r s (!b) b) (v : Bool) :
    Change x r s (!b) b (trial r s) v (!v) v := by
  have h := (g.turn (trial r s)).round
  rw [program,selected,available] at h
  refine ⟨g,?_⟩
  rw [show trial r s+1=done r s+0 by rfl,reported,Stock.latch,run_add]
  have e : cell (!v) v 0=post 1 (Head.replaceFirst (triple true (!b) b) v) := by
    cases b <;> cases v <;> rfl
  rw [e]
  exact write h v

end Rule30.TagRelay.Veto
