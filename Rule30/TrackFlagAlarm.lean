import Rule30.TrackFlagStart

/-! Run the full eight-phase fixed interpreter after an authenticated
start. The external reader has no input word or required launch date.
It still has a calibrated clock, finite parser and successive Visit
procedure. Its terminal sample is a physical low on the same orbit. -/
namespace Rule30.TrackFlag.Alarm
open TrackBeacon
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Twin.Fixed (P)
open Fixed (counted marked installed packed serial)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600

def attempt (a : Mount) (n k t : Nat) :=
  ∃l, Start.test a P (counted n) l ∧
    ∃r Q z, Visit a.frozen (frame a.x l) k r Q z ∧ t=l+r

def hit (a : Mount) (t : Nat) :=
  ∃n k,attempt a n k t ∧ run a.x t (pin a.frozen k 0+↑t)=false

def pulse (a : Mount) (v : Word) (t : Nat) :=
  ∃k,a.track P v k t ∧ run a.x t (pin a.frozen k 0+↑t)=false

variable (q : Nat) (b : Bool) (m n k t : Nat)

theorem launches :
    let a := marked q b (counted m)
    attempt a n k t ↔ n=m ∧ a.track P (counted m) k t := by
  intro a
  constructor
  · rintro ⟨l,d,v⟩
    obtain ⟨e,f⟩ := (Start.unique Track.Twin.Fixed.nonempty m n).mp d
    subst l
    exact ⟨e,v⟩
  rintro ⟨rfl,v⟩
  exact ⟨_,Start.accepted Track.Twin.Fixed.nonempty q b _,v⟩

theorem physical :
    let a := marked q b (counted m)
    hit a t ↔ pulse a (counted m) t := by
  intro a
  constructor
  · rintro ⟨j,i,d,v⟩
    exact ⟨i,((launches q b m j i t).mp d).2,v⟩
  rintro ⟨i,d,v⟩
  exact ⟨m,i,(launches q b m m i t).mpr ⟨rfl,d⟩,v⟩

variable (p : Two.CM.Table) (s : Two.CM.State)

theorem actual (a : Mount) :
    (∃t,pulse a (packed p s) t) ↔ Two.CM.Terminates p s := by
  have e : (∃k,Last P (packed p s) k) ↔ Two.CM.Terminates p s :=
    (TrackBeacon.stops _ _).symm.trans
      ((Track.Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
        ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))
  rw [←e]
  constructor
  · rintro ⟨t,k,v,g⟩
    exact ⟨k,(Mount.sent v).mp g⟩
  rintro ⟨k,h⟩
  obtain ⟨t,v⟩ := Mount.witnessed h.1 a
  exact ⟨t,k,v,(Mount.sent v).mpr h⟩

theorem cm :
    (∃t,hit (installed p s q b) t) ↔ Two.CM.Terminates p s :=
  (exists_congr (physical q b (serial p s))).trans (actual p s (installed p s q b))

theorem commands (v : attempt (installed p s q b) n k t) :
    n=serial p s ∧
    let a := installed p s q b
    head a.frozen (frame a.x t) k=tip (queue P (packed p s) k) ∧
    (run a.x t (pin a.frozen k 0+↑t)=false ↔ Last P (packed p s) k) := by
  obtain ⟨e,g⟩ := (launches q b (serial p s) n k t).mp v
  exact ⟨e,Mount.command g,Mount.sent g⟩

end Rule30.TrackFlag.Alarm
