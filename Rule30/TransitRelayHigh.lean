import Rule30.TransitRelayEvent

/-!
Every gate can issue a carry of arbitrary length. At each visited
address the old and new high digits are literal up to complement,
and the crossing output is used at the next visit.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)
open HeadContact (Train Reaches probe write digit)

def test (x : Row) (i : Nat) := probe x 4 (clock.distance (i+3))
def writeBit (x : Row) (i : Nat) := write x 4 (clock.distance (i+3))

private theorem digit_high (n i : Nat) : digit n (i+3)=digit (n/8) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [digit,decide_eq_true_eq]
  rw [show 2^(i+3+1)=8*2^(i+1) by
    rw [show i+3+1=3+(i+1) by omega,Nat.pow_add],
    show 2^(i+3)=2^i*8 by rw [Nat.pow_add],
    ← Nat.mod_mul_right_div_self,Nat.le_div_iff_mul_le (by decide)]

namespace State
variable (s : State) (g : Gate) (i : Nat)

theorem command :
    Reaches (frame (s.encode g) (time g s.bits)) 4 (clock.distance (i+3)) ↔
      (s.bits.t ^^ eval g s.bits.u s.bits.v)=true ∧ 2^i ∣ s.high+1 := by
  rw [time,s.sample]
  change (s.iter g s.bits.wait).visit g i ↔ _
  rw [visited,control,s.pay_result,s.pay]
  simp [Bits.go,Bits.lastPhase,Bits.active,out,Bits.mix]

theorem hit (h : s.visit g i) :
    s.scan g (ray i)= !digit s.high i ∧
    test (s.scan g) i= !digit s.high i ∧
    writeBit (s.scan g) i= !digit (s.next g).high i := by
  rw [visit,s.installed] at h
  have a := clock.visit (n:=s.rank g) (i:=i+3) h
  rw [digit_high,digit_high,← s.rank_next,s.quotient,(s.next g).quotient] at a
  rw [s.installed]
  exact a

/-- Count visits at every programmed round, including the ones
that do not deliver a carry. No intervening round visits this ray. -/
theorem reuse (h : s.visit g i) :
    let next := s.iter g (2^(i+3))
    next.visit g i ∧ test (next.scan g) i=writeBit (s.scan g) i ∧
       ∀ k, 0<k → k<2^(i+3) → ¬(s.iter g k).visit g i := by
  have e (k : Nat) : (s.iter g k).scan g=clock.phase (s.rank g+1+k) := by
    rw [installed,Train.install,rank_iter,show s.rank g+k+1=s.rank g+1+k by omega]
  rw [visit,s.installed] at h
  have a := clock.reuse (n:=s.rank g+1) (i:=i+3) h
  simp only [visit,e,s.installed,Train.install,test,writeBit]
  exact a

/-- Each address is reached repeatedly from every input. -/
theorem future (k : Nat) (le : s.rank g+1≤2^(i+3)*k) :
    (s.iter g (2^(i+3)*k-(s.rank g+1))).visit g i := by
  rw [visit,installed,Train.install,rank_iter]
  apply (clock.scheduled _ _).mpr
  exact ⟨k,by omega⟩

end State
end Rule30.Transit.Relay
