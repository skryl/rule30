import Rule30.LampRenewCount

/-!
The minimum contiguous interval for a test of every switch has
nineteen cells. The fewest distinct sites are achieved separately by
the thirteen-site test, which ranges one more cell west.
-/
namespace Rule30.Quick.LampRenew.Every

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- In an interval one cell narrower, use four clock taps instead
of the two used in the scattered test. -/
def sync (u : Row) := u (-6)=true ∧ u (-5)=false ∧ u (-4)=true ∧ u (-1)=false

def compact (u : Row) := sync u ∧ switch (sample u)=true

def band : List Int := [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12]

theorem width : band.length=19 ∧ ∀ i∈band, -6≤i ∧ i≤12 := by
  refine ⟨rfl,?_⟩
  intro i l
  simp [band] at l
  omega

theorem localCompact : Reads band compact := by
  intro u v h
  have p : sample u=sample v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [sample,sample,Plan.Packed.pack_bit,Plan.Packed.pack_bit]
    by_cases l : i<12
    · rw [h (1+↑i) (by simp [band];omega),h 1 (by decide)]
    simp [l]
  rw [compact,compact,p,sync,sync,h (-6) (by decide),h (-5) (by decide),
      h (-4) (by decide),h (-1) (by decide)]

theorem exactCompact : Exact compact := by
  intro x h t
  rw [←reports h]
  have p := h.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at p
  rw [p,compact,alarm,←and_assoc]
  apply and_congr_left'
  have q : ∀ i : Fin 8, sync (state i.val 0) ↔
      (state i.val 0 (-7)=true ∧ state i.val 0 (-6)=true) := by
    unfold sync
    decide +kernel
  exact q ⟨t%8,by omega⟩

end Rule30.Quick.LampRenew.Every
