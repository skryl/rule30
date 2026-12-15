import Rule30.CompassBellCrestTempoFieldCarryRecurTagRead

/-! After the input blocks, complete H generations double in size.
The alternating Queue launches in this suffix are genuine occupied
and empty bits of a still-growing cyclic tag tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)

theorem copies (n : Nat) (v : Word) :
    Path (cfg 8 (hs n++v)) (32*n) (cfg 8 (v++hs (2*n))) := by
  induction n generalizing v with
  | zero => simp [hs,Path,go,iterateSource]
  | succ n ih =>
    have p : Path (cfg 8 (H++(hs n++v))) 32
        (cfg 8 ((hs n++v)++hs 2)) := pass 8 H _ (by decide)
    have q := ih (v++hs 2)
    rw [←List.append_assoc] at q
    rw [hs,List.append_assoc,show 32*(n+1)=32+32*n by omega,
      show 2*(n+1)=2+2*n by omega,hsAppend,←List.append_assoc v]
    exact p.then q


def renew (n : Nat) := cfg 8 (hs n)

theorem generation (n : Nat) : Path (renew n) (32*n) (renew (2*n)) := by
  simpa only [renew,List.append_nil,List.nil_append] using copies n []

theorem doubles (n k : Nat) : ∃i,go (renew n) i=renew (2^k*n) := by
  induction k with
  | zero => exact ⟨0,by rw [Nat.pow_zero,Nat.one_mul];rfl⟩
  | succ k ih =>
    obtain ⟨i,h⟩ := ih
    refine ⟨i+32*(2^k*n),?_⟩
    rw [plus,h,(generation _).1,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]

theorem starts (w : Word) : ∃t n,0<n ∧ go (start w) t=renew n := by
  obtain ⟨n,h⟩ := after w w.length
  rw [List.drop_length,blocks,List.nil_append,reg] at h
  cases e : current w w.length
  · rw [e] at h
    exact ⟨date w w.length,n+1,by omega,h⟩
  rw [e] at h
  refine ⟨date w w.length+(piece false).length,n+2,by omega,?_⟩
  rw [plus,h,show trailer true=block true false by rfl,one,←hsAppend]
  rfl

theorem grows (w : Word) :
    ∃n,0<n ∧ ∀k,∃t,(go (start w) t).tape.length=32*(2^k*n) := by
  obtain ⟨t,n,a,h⟩ := starts w
  refine ⟨n,a,fun k => ?_⟩
  obtain ⟨i,u⟩ := doubles n k
  refine ⟨t+i,?_⟩
  rw [plus,h,u]
  exact hsLength _

theorem alternates (w : Word) (k : Nat) (g : w.length≤k) :
    current w (k+1)=(!current w k) ∧ menu w k=false ∧
      mark (seed w) k=false := by
  have h := fresh w k g
  have a := (raw w k).2.2.2.2.2
  rw [a,h]
  unfold current
  rw [state,h]
  simp [result]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
