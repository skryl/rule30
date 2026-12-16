import Rule30.TrackQuorumRaw

/-! Correctness for every valid clock, including every tick between
appointments. The sole possible report in a block comes at tick one. -/
namespace Rule30.TrackQuorum.Raw
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackPairRead.Serial (armed)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem update (f : Nat → Bool) (t : Nat) :
    next (armed f t) (action t (f t))=armed f (t+1) ∧
    announce (armed f t) (action t (f t))=TrackPairRead.Serial.fires f t := by
  rw [TrackPairRead.Serial.armed.eq_2,TrackPairRead.Serial.fires]
  have e : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases e with e|e|e <;> cases h : f t <;>
    simp [action,e,next,announce]

variable {p : CTS.Program} {c : Clock} {w : Word} {t : Nat}

theorem one (a : Valid c)
    (s : state (signal p c ((Queue.code p).row w)) (stride p*t)=
      value (armed (strobed p c ((Queue.code p).row w)) t)) :
    state (signal p c ((Queue.code p).row w)) (stride p*(t+1))=
      value (armed (strobed p c ((Queue.code p).row w)) (t+1)) ∧
    ∀i,i<stride p → fires (signal p c ((Queue.code p).row w)) (stride p*t+i)=
      (decide (i=1) && TrackPairRead.Serial.fires (strobed p c ((Queue.code p).row w)) t) := by
  obtain ⟨n,e⟩ := spacing p
  rw [Nat.mul_succ]
  have h := sample p w a t
  have u := update (strobed p c ((Queue.code p).row w)) t
  rw [←u.1,←u.2]
  rw [e] at h s ⊢
  exact frame n s h

theorem aligned (p : CTS.Program) (w : Word) (a : Valid c) (t : Nat) :
    state (signal p c ((Queue.code p).row w)) (stride p*t)=
      value (armed (strobed p c ((Queue.code p).row w)) t) := by
  induction t with
  | zero => rw [Nat.mul_zero];rfl
  | succ t ih => exact (one a ih).1

theorem exact (p : CTS.Program) (w : Word) (a : Valid c) (u : Nat) :
    fires (signal p c ((Queue.code p).row w)) u=true ↔
      ∃t,u=stride p*t+1 ∧ TrackPairRead.Serial.fires (strobed p c ((Queue.code p).row w)) t=true := by
  have h := enough p
  constructor
  · intro f
    have v := (one a (aligned p w a (u/stride p))).2 _ (Nat.mod_lt u (by omega))
    rw [Nat.div_add_mod,f,eq_comm,Bool.and_eq_true,decide_eq_true_eq] at v
    exact ⟨_,by rw [←v.1,Nat.div_add_mod],v.2⟩
  rintro ⟨t,rfl,b⟩
  rw [(one a (aligned p w a t)).2 1 (by omega),b]
  rfl

end Rule30.TrackQuorum.Raw
