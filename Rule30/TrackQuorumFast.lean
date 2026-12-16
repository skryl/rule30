import Rule30.TrackQuorumAlarm

/-! Polynomial strobe dates in the numerical candidate label.
The cutoff is exponential in cyclic tag steps. Each strobe takes
P physical ticks for the given panel. This theorem places no
constant-time bound on the external calibration of the read path. -/
namespace Rule30.TrackQuorum.Fast
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open DoubleRelay.Bobbin.Track
open TrackPairRead.Serial (proposal short returns fires report mark)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem cost (z : Word) : 24*16^z.length≤last z ∧ last z<48*16^z.length := by
  obtain ⟨a,b⟩ := band z
  have c : 16^z.length=2^(4*z.length) := (Nat.pow_mul 2 4 z.length).symm
  have h := (room z).1
  rw [Nat.pow_succ] at b
  rw [c]
  unfold last
  omega

theorem polynomial (z : Word) : last z<48*(mark z)^4 := by
  have l := Nat.pow_le_pow_left (TrackPairRead.Serial.markSize z).1 4
  rw [←Nat.pow_mul,Nat.mul_comm z.length, Nat.pow_mul] at l
  exact Nat.lt_of_lt_of_le (cost z).2 (Nat.mul_le_mul_left _ l)

def deadline (n : Nat) := 48*16^(n+1)

theorem small (z : Word) (n : Nat) (l : last z<deadline n) : (proposal z).length≤n := by
  have g := (cost z).1
  have h : z.length≤n+1 := by
    by_cases p : z.length≤n+1
    · exact p
    have b := Nat.pow_le_pow_right (by decide : 0<16) (show n+1+1≤z.length by omega)
    rw [Nat.pow_succ] at b
    unfold deadline at l
    omega
  cases z with
  | nil => exact Nat.zero_le _
  | cons b z =>
    rw [List.length_cons] at h
    cases b
    · exact Nat.le_trans (short z) (by omega)
    exact Nat.le_of_succ_le_succ h

theorem byDate (p : CTS.Program) (w : Word) (n : Nat) :
    (∃t,t<deadline n ∧ fires (signal p ((Queue.code p).row w)) t=true) ↔
      ∃k,k≤n ∧ CTS.halted (iterateSource CTS.next (CTS.initial p w) k) := by
  constructor
  · rintro ⟨t,l,g⟩
    obtain ⟨a,b⟩ := (exactAt p w t).mp g
    obtain ⟨k,c,d⟩ := TrackPairRead.sound _ _ b
    exact ⟨k,Nat.le_trans c (small (label t) n (by omega)),d⟩
  rintro ⟨k,l,g⟩
  obtain ⟨h,a,b⟩ := TrackPairRead.solution _ k g
  let z := true::h
  have s := order z
  have e : label (last z)=z := labelWithin (by omega) (Nat.le_refl _)
  refine ⟨last z,?_,(exactAt p w _).mpr ?_⟩
  · exact Nat.lt_of_lt_of_le (cost z).2 (Nat.mul_le_mul_left 48
      (Nat.pow_le_pow_right (by decide) (show z.length≤n+1 by simp [z];omega)))
  rw [e]
  exact ⟨rfl,b⟩

theorem resultAt (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ fires (signal p ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,g⟩
    exact (Phase.result p w).mp ⟨_,(recover ((report _ _).mp g)).2⟩
  intro g
  obtain ⟨h,a⟩ := (Phase.result p w).mpr g
  let z := List.replicate cut false ++ true::h
  have e : proposal z=h := returns h cut
  have v : cut<z.length := by simp [z]
  have l : cut<last z := by
    have c : z.length<16^z.length := Nat.lt_pow_self (by decide)
    have d := (cost z).1
    omega
  exact ⟨last z,l,(report _ _).mpr (process (z:=z) (by rw [e];exact a))⟩

theorem cm2 (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let X := Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p c))
    (∃t,cut<t ∧ fires (signal Fixed.source X) t=true) ↔ Two.CM.Terminates p c :=
  (resultAt Fixed.source _ cut).trans ((Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
    ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

theorem twinCM (p : Two.CM.Table) (c : Two.CM.State) (cut : Nat) :
    let X := Twin.Fixed.row (Two.CM.program p) (Two.CM.start p c)
    (∃t,cut<t ∧ fires (signal Twin.Fixed.program X) t=true) ↔ Two.CM.Terminates p c :=
  (resultAt Twin.Fixed.program _ cut).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p c)).trans
      ((Two.CM.correct p c).trans (Two.CM.partialRun p c)))

end Rule30.TrackQuorum.Fast
