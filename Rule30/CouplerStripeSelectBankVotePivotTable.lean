import Rule30.CouplerStripeSelectBankVoteForkResult

/-! In the frame moving east, the initial 45 cells at
offsets −13 through 31 give two successive returns. The low pair
is 00, 11, 01 with the more western bit written last. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Pivot
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
theorem block {w a b c z p : Nat}
    (h : Select.evolve w p=a ∧ Select.evolve a p=b ∧
      Select.evolve b p=c ∧ Select.evolve c p=z) :
    Select.evolve w (p+p+p+p)=z := by
  rw [Select.add w (p+p+p),Select.add w (p+p),Select.add w p,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem part0 : Select.evolve 0x1bc5a7a76000 8192=0x1bc5a7a76149 := by
  apply block (p:=2048) (a:=0x1bc5a7a66029) (b:=0x1bc5a7a726dd) (c:=0x1bc5a7a6331a)
  decide +kernel

theorem part1 : Select.evolve 0x1bc5a7a76149 8192=0x1bc5a7a7600b := by
  apply block (p:=2048) (a:=0x1bc5a7a661c1) (b:=0x1bc5a7a7275c) (c:=0x1bc5a7a63219)
  decide +kernel

theorem part2 : Select.evolve 0x1bc5a7a7600b 8192=0x1bc5a7a76146 := by
  apply block (p:=2048) (a:=0x1bc5a7a66024) (b:=0x1bc5a7a726d7) (c:=0x1bc5a7a63311)
  decide +kernel

theorem part3 : Select.evolve 0x1bc5a7a76146 8192=0x1bc5a7a76003 := by
  apply block (p:=2048) (a:=0x1bc5a7a661cb) (b:=0x1bc5a7a72751) (c:=0x1bc5a7a63215)
  decide +kernel

theorem part4 : Select.evolve 0x1bc5a7a76003 8192=0x1bc5a7a7614a := by
  apply block (p:=2048) (a:=0x1bc5a7a6602b) (b:=0x1bc5a7a726de) (c:=0x1bc5a7a63318)
  decide +kernel

theorem part5 : Select.evolve 0x1bc5a7a7614a 8192=0x1bc5a7a76009 := by
  apply block (p:=2048) (a:=0x1bc5a7a661c2) (b:=0x1bc5a7a7275f) (c:=0x1bc5a7a6321a)
  decide +kernel

theorem part6 : Select.evolve 0x1bc5a7a76009 8192=0x1bc5a7a76145 := by
  apply block (p:=2048) (a:=0x1bc5a7a66026) (b:=0x1bc5a7a726d5) (c:=0x1bc5a7a63313)
  decide +kernel

theorem part7 : Select.evolve 0x1bc5a7a76145 8192=0x1bc5a7a76001 := by
  apply block (p:=2048) (a:=0x1bc5a7a661c9) (b:=0x1bc5a7a72753) (c:=0x1bc5a7a63216)
  decide +kernel

theorem outward : Select.evolve 0x1bc5a7a76000 32768=0x1bc5a7a76003 := by
  exact block (p:=8192) (a:=0x1bc5a7a76149) (b:=0x1bc5a7a7600b) (c:=0x1bc5a7a76146)
    ⟨part0,part1,part2,part3⟩

theorem home : Select.evolve 0x1bc5a7a76003 32768=0x1bc5a7a76001 := by
  exact block (p:=8192) (a:=0x1bc5a7a7614a) (b:=0x1bc5a7a76009) (c:=0x1bc5a7a76145)
    ⟨part4,part5,part6,part7⟩

end Rule30.WriteChain.Select.Bank.Vote.Pivot
