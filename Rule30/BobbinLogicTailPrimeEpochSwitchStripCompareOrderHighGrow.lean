import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighCycle

/-! At phase zero of the two-bit register, 17 known sites force
108 known sites after 108 cycles. Each call of certify k checks
all 2^k possible extensions at that intermediate date. No extension
is selected by the compiler. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High

def band (n : Nat) (p : Fin 8) : Block := ⟨n,(shape p).word⟩

def source := band 17 0

def field := band 108 0

private theorem line0 : Forces (band 17 0) (band 48 2) 34 := by
  have a0 : Forces (band 17 0) (band 23 3) 7 := certify 0 (by decide +kernel)
  have a1 : Forces (band 23 3) (band 31 3) 8 := certify 0 (by decide +kernel)
  have a2 : Forces (band 31 3) (band 35 3) 4 := certify 1 (by decide +kernel)
  have a3 : Forces (band 35 3) (band 36 2) 3 := certify 1 (by decide +kernel)
  have a4 : Forces (band 36 2) (band 38 1) 3 := certify 0 (by decide +kernel)
  have a5 : Forces (band 38 1) (band 40 2) 1 := certify 1 (by decide +kernel)
  have a6 : Forces (band 40 2) (band 48 2) 8 := certify 0 (by decide +kernel)
  exact Forces.thenRun (Forces.thenRun (Forces.thenRun (Forces.thenRun (Forces.thenRun (Forces.thenRun a0 a1) a2) a3) a4) a5) a6

private theorem line1 : Forces (band 48 2) (band 79 3) 33 := by
  have a0 : Forces (band 48 2) (band 54 2) 8 := certify 0 (by decide +kernel)
  have a1 : Forces (band 54 2) (band 63 2) 8 := certify 0 (by decide +kernel)
  have a2 : Forces (band 63 2) (band 64 3) 1 := certify 1 (by decide +kernel)
  have a3 : Forces (band 64 3) (band 68 2) 7 := certify 0 (by decide +kernel)
  have a4 : Forces (band 68 2) (band 77 2) 8 := certify 0 (by decide +kernel)
  have a5 : Forces (band 77 2) (band 79 3) 1 := certify 2 (by decide +kernel)
  exact Forces.thenRun (Forces.thenRun (Forces.thenRun (Forces.thenRun (Forces.thenRun a0 a1) a2) a3) a4) a5

private theorem line2 : Forces (band 79 3) (band 92 3) 20 := by
  have a0 : Forces (band 79 3) (band 84 3) 4 := certify 0 (by decide +kernel)
  have a1 : Forces (band 84 3) (band 88 3) 8 := certify 0 (by decide +kernel)
  have a2 : Forces (band 88 3) (band 91 3) 4 := certify 1 (by decide +kernel)
  have a3 : Forces (band 91 3) (band 91 0) 1 := certify 0 (by decide +kernel)
  have a4 : Forces (band 91 0) (band 92 1) 1 := certify 2 (by decide +kernel)
  have a5 : Forces (band 92 1) (band 92 3) 2 := certify 1 (by decide +kernel)
  exact Forces.thenRun (Forces.thenRun (Forces.thenRun (Forces.thenRun (Forces.thenRun a0 a1) a2) a3) a4) a5

private theorem line3 : Forces (band 92 3) (band 100 3) 16 := by
  have a0 : Forces (band 92 3) (band 93 3) 4 := certify 5 (by decide +kernel)
  have a1 : Forces (band 93 3) (band 99 2) 7 := certify 0 (by decide +kernel)
  have a2 : Forces (band 99 2) (band 100 2) 4 := certify 1 (by decide +kernel)
  have a3 : Forces (band 100 2) (band 100 3) 1 := certify 0 (by decide +kernel)
  exact Forces.thenRun (Forces.thenRun (Forces.thenRun a0 a1) a2) a3

private theorem line4 : Forces (band 100 3) (band 108 0) 5 := by
  have a0 : Forces (band 100 3) (band 102 0) 1 := certify 2 (by decide +kernel)
  have a1 : Forces (band 102 0) (band 104 1) 1 := certify 0 (by decide +kernel)
  have a2 : Forces (band 104 1) (band 106 3) 2 := certify 1 (by decide +kernel)
  have a3 : Forces (band 106 3) (band 108 0) 1 := certify 0 (by decide +kernel)
  exact Forces.thenRun (Forces.thenRun (Forces.thenRun a0 a1) a2) a3

theorem grow : Forces source field 108 :=
  Forces.thenRun (Forces.thenRun (Forces.thenRun (Forces.thenRun line0 line1) line2) line3) line4

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
