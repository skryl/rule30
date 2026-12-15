import Rule30.CompassSealScanDigits

/-!
Exactness of the finite per-digit checks on every putative
encoding, including irregular bit streams and guessed boundaries.
-/
namespace Rule30.Rotor.Front.Pair.Compass.SealScan

open Pulse (Word)
open Plan (Target)

theorem put (x : Option (Word × Nat)) (a b : Bool) (v : Word) (t : Nat) :
    ((fun w => (a::w.1,w.2)) <$> x)=some (b::v,t) ↔
      a=b ∧ x=some (v,t) := by
  cases x <;> simp [and_assoc,Prod.ext_iff]

theorem noPut (x : Option (Word × Nat)) (a : Bool) (t : Nat) :
    ((fun w => (a::w.1,w.2)) <$> x)≠some ([],t) := by
  cases x <;> simp

variable (p : Target)

theorem empty (q : p.Phase) (o : Bool) (r : Fin 13) (n t : Nat) :
    parse p q o r n=some ([],t) ↔ r.val=0 ∧ n=t := by
  rw [parse]
  split
  · rename_i h; simp [h]
  rename_i h
  split
  · simp [h]
  dsimp only
  split
  · rw [iff_false_intro (noPut _ _ _)]
    simp [h]
  simp [h]

theorem more (q : p.Phase) (o : Bool) (r : Fin 13) (n t : Nat) (b : Bool) (v : Word) :
    let s := advance o r (n%64)
    parse p q o r n=some (b::v,t) ↔
      r.val=Bell.label (active p q) (some b) ∧ n≠0 ∧
      n%64=expected p q o r s ∧
      parse p (p.inc q) (!o) s (n/64)=some (v,t) := by
  dsimp only
  rw [parse]
  constructor
  · split
    · simp
    split
    · simp
    rename_i ne
    dsimp only
    split
    · rename_i h
      rw [put]
      rintro ⟨rfl,g⟩
      exact ⟨h.1,ne,h.2,g⟩
    simp
  rintro ⟨h,a,d,f⟩
  have e := symbol _ _ _ h
  rw [if_neg (by rw [h];exact nonzero _ _),if_neg a]
  dsimp only
  rw [if_pos ⟨by rw [e,h],d⟩,put]
  exact ⟨e,f⟩

theorem parsed (z j n : Nat) (r : Fin 13) (v : Word) :
    parse p (Bell.phase p j) (Bell.odd j) r n=some (v,Bell.terminal z) ↔
      r=code p j v ∧ n=Bell.body p z j v := by
  induction v generalizing r j n with
  | nil => rw [empty,Fin.ext_iff];rfl
  | cons b v ih =>
    have f := Bell.small p j b v.head?
    have k : Bell.digit p j b v.head?<64 := by rw [Bell.digit];omega
    have rem : Bell.body p z j (b::v)%64=Bell.digit p j b v.head? := by
      rw [Bell.body];omega
    have div : Bell.body p z j (b::v)/64=Bell.body p z (j+1) v := by
      rw [Bell.body];omega
    have a := more p (Bell.phase p j) (Bell.odd j) r n (Bell.terminal z) b v
    dsimp only at a
    rw [a,Sentinel.increment,←Bell.reverse,ih]
    constructor
    · rintro ⟨h,_,g,e,d⟩
      have r1 : r=code p j (b::v) := Fin.ext h
      subst r
      rw [e,digit] at g
      exact ⟨rfl,by rw [Bell.body];omega⟩
    rintro ⟨rfl,rfl⟩
    rw [rem,div,turn,digit]
    have h := (Bell.shape p z j (b::v)).1
    rw [Bell.terminal] at h
    exact ⟨rfl,by omega,rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.SealScan
