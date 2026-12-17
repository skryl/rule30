import Rule30.TrackFlagClusterTransfer

/-! Only the clock selects windows. All packet and marker bits
still come from the single physical path. Every Solo report is
preserved at its new time, with silence everywhere else. -/
namespace Rule30.TrackPairRead.Cluster
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Glide (P pos)
open TrackFlag.Walk (edge epoch within)
open TrackFlag.Slate.Shift (strobe)
open Solo (Stamp)
set_option Elab.async false
set_option maxHeartbeats 2100000

def localTime (p : CTS.Program) (m t : Nat) :=
  t-origin (P p) m (clock (P p) m t)

def active (p : CTS.Program) (m t : Nat) :=
  0<rank (P p) m t ∧ epoch p (localTime p m t)=clock (P p) m t

instance (p : CTS.Program) (m t : Nat) : Decidable (active p m t) := by
  unfold active;infer_instance

def query (p : CTS.Program) (m : Nat) (f : Nat → Bool) (t : Nat) :=
  if active p m t then Recall.query p (replay p m f) (localTime p m t) else false

variable {p : CTS.Program} {m i j t : Nat}

theorem paired (h : i∈Recall.visits p t) :
    0<epoch p i ∧ epoch p i≤epoch p t ∧ group (epoch p i)=group (epoch p t) := by
  obtain ⟨d,j,l,u,g⟩ := Recall.found h
  have r := Recall.samples g
  have y := Solo.during (p:=p) (t:=i) (e:=j) (by omega) (by omega)
  rw [y]
  have q := Recall.enabledAt d l u
  have h := Recall.location d.1
  have b := Recall.index (epoch p t)
  have c := TrackFlag.Slate.inside (a:=Recall.base (epoch p t)) d.1
    (Nat.dvd_of_mod_eq_zero (by rw [h.2.2];exact h.1.2))
    (Nat.sub_le _ _) (by rw [h.2.2];omega)
  exact ⟨Nat.pos_of_ne_zero (TrackFlag.Slate.alive q),u,
    fixed (epoch p t) _ (Nat.le_trans c.1 l) (Nat.lt_of_le_of_lt u (below _))⟩

theorem original (a : Stamp p) (w : Word) (m t : Nat) :
    let x := (Queue.code p).row w
    Recall.query p (replay p m (input (strobe p) m x)) t=Solo.hit p (Solo.input (strobe p) x) t := by
  dsimp only
  rw [←Recall.atTick a]
  exact Recall.factors (fun i g => observed p w m (paired g).1)

theorem shifted (p : CTS.Program) (m : Nat) (l : 0<epoch p t) :
    active p m (liftTime p m t) ∧ localTime p m (liftTime p m t)=t := by
  have g := slot p m l
  have d : localTime p m (liftTime p m t)=t := by
    rw [localTime,g,liftTime,Nat.add_sub_cancel_left]
  refine ⟨⟨?_,by rw [d,g]⟩,d⟩
  have a : start (P p) m (group (epoch p t))≤liftTime p m t :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  exact Nat.lt_of_lt_of_le (groupPos _) ((reached m (pos p) (groupPos _)).mp a)

theorem back (g : active p m t) :
    0<epoch p (localTime p m t) ∧ liftTime p m (localTime p m t)=t := by
  rw [liftTime,g.2]
  exact ⟨positive ..,Nat.add_sub_of_le (begun (pos p) g.1)⟩

theorem yes (a : Stamp p) (w : Word) (m : Nat) (l : 0<epoch p t) :
    let x := (Queue.code p).row w
    query p m (input (strobe p) m x) (liftTime p m t)=Solo.hit p (Solo.input (strobe p) x) t := by
  obtain ⟨g,d⟩ := shifted p m l
  dsimp only
  rw [query,if_pos g,d,original a]

theorem atTick (a : Stamp p) (w : Word) (m t : Nat) :
    let x := (Queue.code p).row w
    query p m (input (strobe p) m x) t=true ↔
    ∃j,t=liftTime p m j ∧ Solo.hit p (Solo.input (strobe p) x) j=true := by
  dsimp only
  constructor
  · intro h
    rw [query] at h
    split at h
    · rename_i g
      rw [original a] at h
      exact ⟨_,(back g).2.symm,h⟩
    contradiction
  rintro ⟨j,rfl,h⟩
  obtain ⟨e,k,d⟩ := (Solo.atTick a w j).mp h
  have l : 0<epoch p j := by
    rw [k,Solo.appointed]
    exact Nat.pos_of_ne_zero (TrackFlag.Slate.alive (TrackFlag.Slate.confirmed d).1)
  rw [yes a w m l]
  exact h

end Rule30.TrackPairRead.Cluster
