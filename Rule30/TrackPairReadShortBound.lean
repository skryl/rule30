import Rule30.TrackPairReadShortReport

/-! A strobe cutoff characterizes exactly the programs halting
within a prescribed number of cyclic tag steps. -/
namespace Rule30.TrackPairRead.Short
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open Serial (scale proposal live fires)
set_option Elab.async false
set_option maxHeartbeats 1600000

def deadline (q : Panel) (n : Nat) := 144*scale q*2^(8*(n+1)+1)

theorem formula (q : Panel) (n : Nat) :
    deadline q n=4608*(q.P+1)*256^(n+1) := by
  rw [deadline,Nat.pow_succ,Nat.pow_mul,show 2^8=256 by decide,scale,
    show 4608=144*16*2 by decide]
  ac_rfl

theorem sizeBound {p : CTS.Program} {z : Word} {i : Nat} (l : live p z i) (n : Nat) :
    day p z i true<deadline (panel p) n ↔ z.length≤n+1 := by
  obtain ⟨x,y⟩ := band l.1
  have u := (window l true).1
  have v := (window l true).2
  unfold deadline
  constructor
  · intro h
    by_cases e : n+1<z.length
    · have d := Nat.mul_le_mul_left (144*scale (panel p)) (Nat.pow_le_pow_right
        (by decide : 0<2) (by omega : 8*(n+1)+1≤8*z.length))
      omega
    omega
  intro e
  exact Nat.lt_of_lt_of_le v (Nat.le_trans y
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

theorem shrink {z : Word} {n : Nat} (l : z.length≤n+1) : (proposal z).length≤n := by
  cases z with
  | nil => exact Nat.zero_le _
  | cons b z =>
    have h := Serial.short z
    rw [List.length_cons] at l
    cases b <;> rw [proposal] <;> omega

theorem byDate (p : CTS.Program) (w : Word) (n : Nat) :
    (∃t,t<deadline (panel p) n ∧ fires (signal p ((Queue.code p).row w)) t=true) ↔
      ∃k,k≤n ∧ CTS.halted (iterateSource CTS.next (CTS.initial p w) k) := by
  rw [←bound p w n]
  constructor
  · rintro ⟨t,d,r⟩
    obtain ⟨z,i,g,rfl⟩ := recover ((Serial.report ..).mp r)
    exact ⟨proposal z,shrink ((sizeBound g.1 n).mp d),(succeeds ..).mpr ⟨i,g⟩⟩
  rintro ⟨h,l,g⟩
  have b := (succeeds p w (true::h)).mp g
  obtain ⟨i,y⟩ := b
  exact ⟨_,(sizeBound y.1 n).mpr (Nat.succ_le_succ l),(Serial.report ..).mpr (process y)⟩

theorem late (p : CTS.Program) (w : Word) (cut : Nat) :
    (∃t,cut<t ∧ fires (signal p ((Queue.code p).row w)) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←result]
  constructor
  · rintro ⟨t,_,r⟩
    obtain ⟨z,i,g,_⟩ := recover ((Serial.report ..).mp r)
    exact ⟨_,(succeeds ..).mpr ⟨i,g⟩⟩
  rintro ⟨h,g⟩
  let z := List.replicate cut false ++ true::h
  have e : proposal z=h := Serial.returns h cut
  have m : cut<z.length := by simp [z]
  rw [←e] at g
  obtain ⟨i,y⟩ := (succeeds p w z).mp g
  have a := (band y.1.1).1
  have b := (window y.1 true).1
  have c : 8*z.length<2^(8*z.length) := Nat.lt_two_pow_self
  have d := Nat.le_mul_of_pos_left (2^(8*z.length)) (by unfold scale;omega : 0<144*scale (panel p))
  exact ⟨_,by omega,(Serial.report ..).mpr (process y)⟩

end Rule30.TrackPairRead.Short
