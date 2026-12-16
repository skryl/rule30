import Rule30.DoubleRelayBobbinTrackLatchBeam
import Rule30.DoubleRelayBobbinTrackQuietBeamLock
import Rule30.DoubleRelayBobbinTrackLatchScript

/-! After one authenticated triple there is no further schedule to
compute. Three fixed sets of right-moving rays on the same orbit
repeat their packets forever with a common tick period. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Beam
open HiddenTile.Ivy.Fifo (Word)
open Quiet (Locked position)
set_option Elab.async false

def Channel (P v : Word) (r : Nat → Nat) (n k d : Nat) :=
  let t := time P v r k
  Locked (row v) t (position k t) n d

def Link (P v : Word) (r : Nat → Nat) (n k : Nat) :=
  let d := 2^(k+24)
  Channel P v r n k d ∧ Channel P v r n (k+10) d ∧ Channel P v r n (k+20) d

theorem channel (P v : Word) (r : Nat → Nat) {n k d : Nat} (h : 2^(k+4)∣d) :
    Channel P v r n k d ↔ Out P v r n k := Quiet.locked h

theorem link (P v : Word) (r : Nat → Nat) (n k : Nat) :
    Link P v r n k ↔ Three P v r n k := by
  dsimp only [Link,Three]
  rw [channel _ _ _ (Nat.pow_dvd_pow 2 (by omega)),
    channel _ _ _ (Nat.pow_dvd_pow 2 (by omega)),channel _ _ _ (Nat.pow_dvd_pow 2 (by omega))]

variable {P v : Word} {H : Prop}

theorem acquired (h : Emitter P v H) (r : Nat → Nat) (n low : Nat) :
    (∃k,low≤k ∧ 4*n+6≤k ∧ Link P v r n k) ↔ H := by
  constructor
  · rintro ⟨k,_,b,e⟩
    exact no_false h r b ((link ..).mp e)
  intro p
  obtain ⟨j,b,g⟩ := (permanent h n).mpr p
  refine ⟨j+40*low,by omega,by omega,(link ..).mpr ?_⟩
  exact (g r _).2.mpr (Nat.mul_mod_right ..)

theorem locked_dates (h : Emitter P v H) (n : Nat) :
    (∃j,4*n+6≤j ∧ ∀i : Nat,
       let k := j+40*i
       offset v+time P v (fun _ => 0) k=6*2^k ∧
       Link P v (fun _ => 0) (n+i) k) ↔ H := by
  constructor
  · rintro ⟨j,g,f⟩
    exact (acquired h (fun _ => 0) n 0).mp ⟨j,Nat.zero_le _,g,(f 0).2⟩
  intro p
  obtain ⟨j,b,f⟩ := radiate h p n
  exact ⟨j,b,fun i => ⟨(f i).1,(link ..).mpr (f i).2.2⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Beam

namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Script
set_option Elab.async false
variable {m : Nat} (p : Bobbin.Script.Table m) (s : Bobbin.Script.State m)

theorem channels (retry : Nat → Nat) (n low : Nat) :
    (∃k,low≤k ∧ 4*n+6≤k ∧ Beam.Link P (word p s) retry n k) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Beam.acquired (correct p s) retry n low

theorem radiates (n : Nat) :
    (∃j,4*n+6≤j ∧ ∀i : Nat,
       let k := j+40*i
       Beam.offset (word p s)+Beam.time P (word p s) (fun _ => 0) k=6*2^k ∧
       Beam.Link P (word p s) (fun _ => 0) (n+i) k) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  Beam.locked_dates (correct p s) n

end Rule30.DoubleRelay.Bobbin.Track.Latch.Script
