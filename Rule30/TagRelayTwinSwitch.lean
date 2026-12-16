import Rule30.TagRelayTwinInput

/-! The literal admissions, generated trial and unbounded sequence
of renewals use the same contacts as before. Their replacement
contracts transfer across the new register representation. -/
namespace Rule30.TagRelay.Veto.Twin
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass.Siren (after)
open QueueVeto (trial place)
open Head (edited)
open Head.Stream (column launch)

def Enabled (r s : Nat) (a b : Bool) (k : Nat) (v c d : Bool) :=
  Prefix.Switch (localGate r s k) (register r s a b k) v (register r s c d (k+1))

def labelAt (r s : Nat) (a b c d : Bool) (k m : Nat) :=
  if m≤k then register r s a b m else register r s c d m

structure Changed (x : Row) (r s : Nat) (a b : Bool) (k : Nat) (v c d : Bool) : Prop where
  loaded : Loaded x r s a b
  switch : Enabled r s a b k v c d

variable {x : Row} {r s k m : Nat} {a b c d v : Bool}

theorem initial (l : k<done r s) (h : Prefix.Enabled r s a b k v c d) :
    Enabled r s a b k v c d := by
  rw [Enabled,localGate,if_pos l,beforeEnd _ _ _ _ (by omega),beforeEnd _ _ _ _ (by omega)]
  exact @h

theorem first (r s : Nat) (a b v : Bool) : Enabled r s a b (place r) v v b :=
  initial (by have := bounds r s;unfold Veto.done trial;omega) (@Prefix.first r s a b v)

theorem second (r s : Nat) (a b v : Bool) : Enabled r s a b (spare r s) v a v :=
  initial (by have := bounds r s;unfold Veto.done trial;omega) (@Prefix.second r s a b v)

theorem generated (r s : Nat) (b v : Bool) : Enabled r s (!b) b (trial r s) v (!v) v :=
  initial (by unfold Veto.done;omega) (@Prefix.generated r s b v)

theorem late (r s n : Nat) (b : Bool) :
    Enabled r s (!b) b (renew r s n) false false false := by
  have h : Prefix.Enabled r s (!b) b (renew r s n) false false false := @Prefix.suppress r s n b
  rw [Prefix.Enabled,renew,issued,reported,Nat.add_assoc,reported] at h
  rw [Enabled,renew,nextGate,inLap,Nat.add_assoc,inLap,cycle,if_neg (by omega),if_neg (by omega),
    encode,if_neg (by omega),encode,if_neg (by omega)]
  exact @h

theorem Changed.stage (g : Changed x r s a b k v c d) (m : Nat) :
    Radix.Station.Ready (edited x k v (period*m)) (script r s) m (labelAt r s a b c d k m) := by
  induction m with
  | zero =>
    rw [labelAt,if_pos (by omega),edited,Stock.edit,if_pos (by unfold period;omega)]
    exact g.loaded.turn _
  | succ m ih =>
    rcases Nat.lt_trichotomy m k with l|rfl|l
    · rw [labelAt,if_pos (by omega),edited,Stock.edit,if_pos (by unfold period;omega)]
      exact g.loaded.turn _
    · rw [labelAt,if_neg (by omega),edited,show period*(m+1)=period*m+66987+2550 by unfold period;omega,
        Stock.edit.after,Stock.latch,run_add]
      exact (g.switch (y:=Radix.Station.deck (script r s) (m+1)) (g.loaded.turn m).round).1
    rw [labelAt,if_neg (by omega)] at ih
    rw [labelAt,if_neg (by omega),←(trace _ _ _ _ _).2,Nat.mul_succ,edited,
      Stock.edit.post _ _ (by unfold period;omega)]
    exact ih.advance

theorem Changed.cover (g : Changed x r s a b k v c d) :
    Permit.Cover (edited x k v) (labelAt r s a b c d k) where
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

theorem Changed.future (g : Changed x r s a b k v c d) (l : k<m) :
    edited x k v (period*m+66987) 1184=head (after (beginAt r s c d) m) := by
  have h := (g.stage m).round
  rw [labelAt,if_neg (by omega)] at h
  rw [edited,Stock.edit.post _ _ (by unfold period;omega),←(trace _ _ _ _ _).1]
  exact (localGate r s m).pin h

theorem Ready.join (g : Ready x r s a b) (h : Enabled r s a b k v c d) :
    Changed (run x 78) r s a b k v c d := ⟨g,@h⟩

theorem Ready.future (g : Ready x r s a b) (h : Enabled r s a b k v c d) (l : k<m) :
    Prefix.edit x k v (Prefix.event m) 1184=head (after (beginAt r s c d) m) := by
  rw [Prefix.event,Prefix.shifted];exact (g.join @h).future l

end Rule30.TagRelay.Veto.Twin
