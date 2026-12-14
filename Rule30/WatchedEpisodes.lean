import Rule30.WatchedLoop

/-!
A finite example with a repeated control sequence and a physical exit.
A fresh 1 written outside the original word decides between a later
alarm and permanent suspension. No change is made in the ordinary run.
-/
namespace Rule30.Watched.Episodes

def seed := 0x71a09
def localByte (w k : Nat) := word w k%256
def edited := word seed 7 ^^^ 2^45

private theorem check :
    quietFor seed 59=true ∧ mark (word seed 59)=true ∧
    quietFor edited 28=true ∧ Locked (word edited 28) := by
  unfold Locked
  decide +kernel

theorem firing : first seed 240 := by
  rw [first_iff]
  exact ⟨59,rfl,(checks _ _).mp check.1,check.2.1⟩

theorem early : live seed 59 := (checks _ _).mp check.1

/-- Two complete repetitions, eleven further matching bytes and an exit. -/
theorem loops :
    (∀ i : Fin 15, localByte seed i.val=localByte seed (i.val+15)) ∧
    (∀ i : Fin 11, localByte seed i.val=localByte seed (i.val+30)) ∧
    localByte seed 11=0xed ∧ localByte seed 26=0xed ∧ localByte seed 41=0xad :=
  by decide +kernel

theorem site (n i : Nat) (e : n≤59) (hi : i<8) :
    run (row seed) (4*n) (2+↑i)=(localByte seed n).testBit i := by
  rw [orbit (before early e),read]
  exact initial _ 8 i hi

theorem unused (i : Int) (h : 21≤i) : row seed i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=2+↑j := ⟨(i-2).toNat,by omega⟩
  rw [read]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : seed<2^19)
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The two rightmost bits are 11. Change the second one only. -/
theorem distant :
    let x := run (row seed) 28
    x 47=true ∧ x 48=true ∧ flip x 47=row edited := by
  rw [show 28=4*7 by decide,orbit (before early (by decide))]
  dsimp only
  refine ⟨(read _ 45).trans (by decide +kernel),(read _ 46).trans (by decide +kernel),?_⟩
  exact (bit_flip _ 45).symm

theorem before_exit :
    (∀ i : Fin 24, localByte seed (7+i.val)=localByte edited i.val) ∧
    localByte seed 31=0x99 ∧ localByte edited 24=0x59 := by decide +kernel

theorem off : ¬ alarm.eventually (flip (run (row seed) 28) 47) := by
  rw [distant.2.2]
  exact suspended edited 28 ((checks _ _).mp check.2.2.1) check.2.2.2

/-- Every extension beyond the 240-site cone has the same first alarm. -/
theorem extension (x : Nat) (h : x%2^240=seed) : first x 240 := by
  have e : Match seed x 240 := (Match.same h).symm
  rw [first_iff]
  exact ⟨59,rfl,e.live 59 (by decide) early,
    ((e.restrict (show 4+4*59≤240 by decide)).later 59).mark.symm.trans check.2.1⟩

end Rule30.Watched.Episodes
