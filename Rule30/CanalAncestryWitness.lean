import Rule30.CanalAncestryBlock

/-! Speed up the certificate by proposing a predecessor in blocks.
Checking one packed forward tick and both free cells suffices. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
open Packet

def correct (v m z y : Nat) :=
  ((y >>> m) == z) && agree m (evolve y 1) v

theorem uniquePreimage {v m z y : Nat} (d : correct v m z y=true) :
    pull v m z=y := by
  rw [correct,Bool.and_eq_true,beq_iff_eq] at d
  let x : Row := fun i => y.testBit i.toNat
  have h : Has x 0 (m+2) y := by
    intro i _
    simp [x]
  have j : Has x (0+↑m) 2 z := by
    intro i _
    rw [←d.1,Nat.testBit_shiftRight]
    unfold x
    congr 1
    omega
  have e := (h.after (m:=m) 1 (by omega)).replace (Nat.le_refl _) d.2
  have a := reconstruct (x:=x) (b:=0) e j
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases c : i<m
  · exact (a i (by omega)).trans (h i (by omega)).symm
  obtain ⟨k,rfl⟩ : ∃ k,i=m+k := ⟨i-m,by omega⟩
  rw [tail,←d.1,Nat.testBit_shiftRight]

/-- An untrusted proposal for five sites at a time. Its 128 entries
are indexed by the two free eastern bits and five output bits. -/
def five (v z : Nat) :=
  let table : Nat := 0x214c710c204a14b635cf94e30a56d7ce35be77df4a14b635cf214c710c2094e30a56d7ce35be77df214c710c204a14b635cf94e30a56d7ce35be77df94e30a56d7ce35be77df4a14b635cf214c710c20
  (z <<< 5) ||| ((table >>> (5*((v &&& 31)+32*(z &&& 3)))) &&& 31)

def guess (a : Block) (z : Nat) :=
  let d := 20-a.width
  let v := a.word <<< d
  (five v (five (v >>> 5) (five (v >>> 10) (five (v >>> 15) z)))) >>> d

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
