import Rule30.TrackFlagWalkCalendar

/-! Arithmetic of the recurring trials. The spacing D in epoch numbers
is the same for all three alignments. D² is at most 32 times the
original epoch, even for the empty word. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (date edge revisit payload stride growth period spacious)
open TrackFlag.Glide (P pos)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {z : Word} {p : CTS.Program} {i k e t : Nat}

def ratio (z : Word) := 65536^stride z

theorem firstSlot (z : Word) (u : i<3) : revisit z i 0<stride z := by
  have a : 2*payload z+1<2*2^z.length := by have := TrackFlag.Walk.fits z;omega
  have h := Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos z.length)
  rw [Nat.mul_left_comm (2^z.length) 2] at h
  simp only [revisit,Nat.mul_zero,Nat.add_zero,stride]
  omega

theorem slotFormula (z : Word) (i k : Nat) : revisit z i k=revisit z i 0+k*stride z := by
  induction k with
  | zero => simp
  | succ k ih => rw [TrackFlag.Walk.revisitNext,ih,Nat.succ_mul,Nat.add_assoc]

theorem nextSlot (z : Word) (u : i<3) (e : Nat) :
    ∃k,e<revisit z i k ∧ revisit z i k≤e+stride z := by
  let k := e/stride z
  have b : k*stride z≤e := Nat.div_mul_le_self ..
  have l := firstSlot z u
  have h : e<(k+1)*stride z := (Nat.div_lt_iff_lt_mul (by omega : 0<stride z)).mp (Nat.lt_succ_self k)
  rw [Nat.succ_mul] at h
  have a := slotFormula z i k
  by_cases r : e<revisit z i k
  · exact ⟨k,r,by omega⟩
  exact ⟨k+1,by rw [TrackFlag.Walk.revisitNext];omega,by rw [TrackFlag.Walk.revisitNext];omega⟩

theorem scaleEdge (p : CTS.Program) (e k : Nat) :
    edge p (e+k)=edge p e*65536^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [←Nat.add_assoc,growth,ih,Nat.pow_succ,Nat.mul_assoc]

theorem edgeFormula (p : CTS.Program) (e : Nat) :
    edge p e=P p*65536^(e+1) := by
  have h := scaleEdge p 0 e
  rw [Nat.zero_add,show edge p 0=P p*65536 from rfl,Nat.mul_assoc,←Nat.pow_succ'] at h
  exact h

theorem monotoneEdge (h : e≤k) : edge p e≤edge p k := by
  rw [edgeFormula,edgeFormula]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem edgeStep (p : CTS.Program) (z : Word) (i k : Nat) :
    edge p (revisit z i (k+1))=edge p (revisit z i k)*ratio z := by
  rw [TrackFlag.Walk.revisitNext,scaleEdge]
  rfl

theorem budget (h : Serial.base (panel p) z≤e) (l : edge p e≤t) :
    5*ratio z≤t ∧ stride z*stride z≤2*t.log2 := by
  have a := Nat.le_trans (TrackFlag.Walk.affordable _ _) h
  have b := Nat.le_trans (TrackFlag.Walk.economical _ _) (Nat.mul_le_mul_left _ h)
  have c := Nat.le_trans (monotoneEdge (p:=p) a) l
  have y : 65536^(stride z+1)≤t := by
    rw [edgeFormula] at c
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (pos p)) c
  have q : 2^(16*(e+1))≤t := Nat.le_trans (Nat.le_mul_of_pos_left _ (pos p)) l
  have j := TrackPairRead.Short.ascending q
  rw [Nat.log2_two_pow] at j
  rw [Nat.pow_succ'] at y
  unfold ratio
  omega

end Rule30.TrackPairRead.Nine
