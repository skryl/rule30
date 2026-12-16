import Rule30.QueueVetoCarryStation

/-! The full moving halting criterion remains true on any one of
these plates. A fixed stationary alarm on that plate covers the
chosen report only. This distinction is preserved by the proof. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Pulse (input source)
open Penta.Veil (rank readAt)
open Penta.Veil.Boot (seed)
open Rekey.Universal (deck clock)
namespace Universal

variable (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat)
local notation "W" => input p s
local notation "S" => seed deck (input p s)

theorem allVisits : Reader.detects (clockAt p s j r) ↔ Two.CM.Terminates p s := by
  rw [Reader.detects,←Penta.Pulse.terminates]
  constructor
  · rintro ⟨i,h⟩
    by_cases b : i<(W).length
    · rw [Reader.initial source _ W (startup p s j r) _ b] at h
      exact Bool.noConfusion h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
    obtain ⟨⟨m,rfl⟩,v⟩ := (Reader.timed source _ W (prepared p s j r)
      (startup p s j r) k (Penta.Pulse.live p s k)).mp h
    exact ⟨m,v⟩
  rintro ⟨m,u⟩
  exact ⟨(W).length+Penta.Pulse.tick m,(flag p s j r m).mpr u⟩

theorem afterEvery (start : Nat) :
    (∃m,start≤m ∧ decision p s j r m=true) ↔ Two.CM.Terminates p s := by
  simp only [flag]
  constructor
  · rintro ⟨m,_,u⟩
    exact (Penta.Pulse.terminates p s).mp ⟨m,u⟩
  intro u
  obtain ⟨m,z⟩ := (Penta.Pulse.permanent p s).mpr u
  exact ⟨max m start,Nat.le_max_right ..,z _ (Nat.le_max_left ..)⟩

theorem afterClock (T : Nat) :
    let c := clockAt p s j r
    ∃n d, chosen p s j<n ∧ (W).length≤n ∧ T<tick deck (2^(rank n)) ∧
      2^(rank n)<d ∧ d<visit p s j r n ∧ c.tap (rank n)<deck.tap (rank (chosen p s j)) ∧
      c.row d (c.tap (rank n))=Reader.mask c (W).length n := by
  obtain ⟨n,d,hn,a,hd,b,f⟩ := indefinitely source deck W (chosen p s j) r clock
    (Nat.le_succ_of_le (fit p s j)) (Penta.Pulse.live p s) T
  have v := Reader.tapsReady source (clockAt p s j r) W
    (prepared p s j r) (startup p s j r) (Penta.Pulse.live p s) n a
  obtain ⟨e,g,l,q⟩ := v
  exact ⟨n,e,hn,a,hd,g,l,f.2.1,q⟩

theorem sound (dense : Bool) (a : Chorus.reports (panel p s j r) dense) :
    Reader.detects (clockAt p s j r) :=
  ⟨_,(stationary p s j r dense).mp a⟩

theorem quiet (dense : Bool) (z : ¬Two.CM.Terminates p s) (t : Nat) :
    ¬Chorus.matchAt (panel p s j r) dense t :=
  fun a => z ((allVisits p s j r).mp (sound p s j r dense ⟨t,a⟩))

theorem recurrent (dense : Bool) (i : Nat) :
    TagRelay.Apex.Beacon.Long.test TagRelay.Apex.Beacon.Long.count dense
      (panel p s j r) (due p s j r+i+Chorus.lag) ↔
      decision p s j r (slot p s j)=true ∧ ∃k,i=2097152*k := by
  rw [same,flag]
  exact Rekey.Universal.held p s (slot p s j) r dense i

theorem cofinal (rounds : Nat → Nat) (dense : Bool) (service : Nat → Prop)
    (available : ∀n,∃m,n≤m ∧ service m) (cut : Nat) :
    (∃m,cut≤m ∧ service m ∧ Chorus.reports (panel p s m (rounds m)) dense) ↔
      Two.CM.Terminates p s := by
  constructor
  · rintro ⟨m,_,_,u⟩
    exact (allVisits p s m (rounds m)).mp (sound p s m (rounds m) dense u)
  intro u
  obtain ⟨n,v⟩ := (Penta.Pulse.permanent p s).mpr u
  obtain ⟨m,l,h⟩ := available (max n cut)
  refine ⟨m,by omega,h,?_⟩
  rw [stationary,flag]
  exact v (slot p s m) (by unfold slot;omega)

end Universal

end Rule30.QueueVeto.Carry
