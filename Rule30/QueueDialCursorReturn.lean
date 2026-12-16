import Rule30.QueueDialCursorScan

/-! A strictly positive wait at an acquired physical cursor. Only small, fixed repetitions are needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
local notation "unitClock" => Portico.unit
variable (q : Clock) (z : q.P=1)
include z

theorem converts (j a b d : Nat) :
    first q.d (q.tap j) (q.row a) (q.row b) d ↔
      Gong.first q (j+1) (q.row a) (q.row b) d := by
  simp only [first,Gong.first,Gong.relative q z,inclusive,Bool.not_eq_true]

theorem template (j a d : Nat) :
    first q.d (q.tap j) (q.row a) q.x d ↔
      0<d ∧ d≤2^(j+1) ∧ 2^(j+1)∣a+d := by
  have h := converts q z j a 0 d
  rw [q.zero] at h
  rw [h,Gong.base q z]

theorem aligned (j a b d : Nat)
    (h : a%2^(j+1)=b%2^(j+1)) :
    first q.d (q.tap j) (q.row a) (q.row b) d ↔ d=2^(j+1) := by
  rw [converts q z,←Gong.self q z _ a]
  simp only [Gong.first,Gong.relative q z,←Bool.not_eq_true,q.residue,h]

theorem repeats (j a b k t : Nat) (h : a%2^(j+1)=b%2^(j+1)) :
    beats q.d (q.tap j) (q.row a) (q.row b) k t ↔ t=2^(j+1)*k := by
  induction k generalizing a t with
  | zero => simp [beats]
  | succ k ih =>
    have e : (a+2^(j+1))%2^(j+1)=b%2^(j+1) := by rw [Nat.add_mod_right,h]
    rw [beats,Nat.mul_succ,Nat.add_comm]
    constructor
    · rintro ⟨u,d,g,v,rfl⟩
      rw [(aligned q z j _ _ _ h).mp g,Gong.relative q z] at v
      rw [(aligned q z j _ _ _ h).mp g,(ih _ _ e).mp v]
    intro f
    exact ⟨_,_,(aligned q z j _ _ _ h).mpr rfl,by rw [Gong.relative q z];exact (ih _ _ e).mpr rfl,f⟩

theorem pulses (j a k t : Nat) (h : 2^(j+1)∣a) :
    beats q.d (q.tap j) (q.row a) q.x k t ↔ t=2^(j+1)*k := by
  rw [←q.zero];apply repeats q z
  simp [Nat.mod_eq_zero_of_dvd h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
