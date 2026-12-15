import Rule30.WatchHeadCanalCadenceWindow

/-! The code uses the tape length and three independent literal
cells. The rightmost initial one determines the number of rings.
No two supported tapes have the same physical row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence

def code := encode (fun w => site (span (w.length/7))) (fun w =>
  Triple.fuel (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false))

variable (k : Nat) (a b c : Bool)

theorem placed : code.row (tape k a b c)=Triple.board (span k) a b c := by
  rw [code,encoded]
  have e : (tape k a b c).length/7=k := by rw [width,size];omega
  rw [e];rfl

theorem firstCell : code.row (tape k true b c)=flip (code.row (tape k false b c))
    (site (span k)+62) := by rw [placed,placed,Triple.firstCell]

theorem middleCell : code.row (tape k a true c)=flip (code.row (tape k a false c))
    (site (span k)+53) := by rw [placed,placed,Triple.middleCell]

theorem lastCell : code.row (tape k a b true)=flip (code.row (tape k a b false))
    (site (span k)+48) := by rw [placed,placed,Triple.lastCell]

theorem right :
    let x := code.row (tape k a b c)
    x (site (span k)+81)=true ∧ ∀ i>site (span k)+81, x i=false := by
  rw [placed]
  intro x
  have h := Triple.installed (span k) a b c
  constructor
  · exact (h 33).trans (by cases a <;> cases b <;> cases c <;> decide +kernel)
  intro i e
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=site (span k)+48+↑j :=
    ⟨(i-(site (span k)+48)).toNat,by omega⟩
  have l : Triple.roof a b c<2^34 := by cases a <;> cases b <;> cases c <;> decide +kernel
  exact (h j).trans (Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega))))

theorem separated {k m : Nat} (h : k<m) : site (span k)<site (span m) := by
  have e : unit k<unit m :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<(2:Nat))).mpr
      (by unfold extent size;omega)
  unfold site span
  omega

theorem injective {k m : Nat} {a b c u v w : Bool}
    (h : code.row (tape k a b c)=code.row (tape m u v w)) :
    k=m ∧ a=u ∧ b=v ∧ c=w := by
  have g := right k a b c
  have z := right m u v w
  rw [h] at g
  have e : k=m := by
    rcases Nat.lt_trichotomy k m with p|p|p
    · have t := separated p
      exact False.elim (Bool.false_ne_true ((g.2 _ (by omega)).symm.trans z.1))
    · exact p
    have t := separated p
    exact False.elim (Bool.false_ne_true ((z.2 _ (by omega)).symm.trans g.1))
  subst m
  rw [placed,placed] at h
  have j := Triple.pins (span k) a b c
  have l := Triple.pins (span k) u v w
  rw [h] at j
  exact ⟨rfl,j.1.symm.trans l.1,j.2.1.symm.trans l.2.1,j.2.2.symm.trans l.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
