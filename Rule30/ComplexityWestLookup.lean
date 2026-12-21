import Rule30.ComplexityWestColumn
import Rule30.BobbinLogicTailPrimeEpochStreamRun

/-!
A location and timing offset for every four-input truth table.
This part indexes the certified 16-tick column words.
-/
namespace Rule30.Complexity.West.Wheel
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {i j k z n d c : Nat}

theorem partBit (hi : i<n) (d z : Nat) :
    lane 16 (part z d n) i=lane 16 z (d+i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,part,show 65536=2^16 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases e : j<16
  · rw [decide_eq_true (by omega : 16*i+j<16*n),Bool.true_and,show 16*(d+i)+j=16*d+(16*i+j) by omega]
  simp [e]

theorem partialHit (l : c<65536) (h : (present 16 (part z d n) n).testBit c=true) :
    ∃i, d≤i ∧ i<d+n ∧ lane 16 z i=c := by
  obtain ⟨i,a,r,b,f⟩ := locate (k:=0) (m:=16) (n:=n) (z:=part z d n) l h
  rw [show r=0 by omega,turns,partBit a] at f
  exact ⟨d+i,by omega,by omega,f⟩

theorem found (l : c<65536) (h : (collect z k).testBit c=true) :
    ∃i<size k, lane 16 z i=c := by
  induction k with
  | zero =>
    obtain ⟨i,_,e,f⟩ := partialHit (d:=0) (n:=45) (z:=z) l h
    exact ⟨i,e,f⟩
  | succ k ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,a,f⟩ := ih h
      exact ⟨i,by unfold size at *;omega,f⟩
    · obtain ⟨i,_,e,f⟩ := partialHit l h
      exact ⟨i,by unfold size at *;omega,f⟩

theorem matchAt (l : c<65536) (h : (fill (collect z 68) k).testBit c=true) :
    ∃i<34861, ∃r≤k, turns (lane 16 z i) r=c := by
  induction k generalizing c with
  | zero =>
    obtain ⟨i,a,f⟩ := found (z:=z) (k:=68) l h
    exact ⟨i,a,0,by omega,f⟩
  | succ k ih =>
    rw [fill,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,a,r,b,f⟩ := ih l h
      exact ⟨i,a,r,by omega,f⟩
    · obtain ⟨v,m,e,g⟩ := shifted l _ h
      obtain ⟨i,a,r,b,f⟩ := ih m g
      exact ⟨i,a,r+1,by omega,by rw [turns,f,e]⟩

theorem lookup (l : c<65536) :
    ∃i<34861, ∃d<16, ∀k, cell i (d+k)=c.testBit (k%16) := by
  obtain ⟨i,a,r,b,f⟩ := matchAt (z:=archive) (k:=15) l (by
    rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true l])
  refine ⟨i,a,r,by omega,fun k => ?_⟩
  have v : lane 16 archive i<65536 := Nat.mod_lt _ (by decide)
  rw [←f,turnsBit v,lane,show 65536=2^16 by decide,Nat.testBit_mod_two_pow,
    decide_eq_true (Nat.mod_lt _ (by decide : 0<16)),Bool.true_and,Nat.testBit_shiftRight,cell]

def truth (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2^n*(f n).toNat + truth f n

theorem truthSmall (f : Nat → Bool) (n : Nat) : truth f n<2^n := by
  induction n with
  | zero => simp [truth]
  | succ n ih =>
    rw [truth,Nat.pow_succ]
    cases f n <;> simp <;> omega

theorem truthBit (f : Nat → Bool) (l : i<n) : (truth f n).testBit i=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [truth,Nat.testBit_two_pow_mul_add _ (truthSmall f n)]
    split
    next e => exact ih e
    next e =>
      rw [show i=n by omega,Nat.sub_self]
      cases f n <;> rfl

end Rule30.Complexity.West.Wheel
