import Rule30.TideWatchFilter

/-! Add the states reached after optionally lowering site 33 every time
the phase is 18. Both eastern bits remain admissible at each step. -/
namespace Rule30.TideKernel.Watch
open Cursor (drive ticks)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
variable {x y z r n t u d : Nat}

def extra : Nat → Nat
  | 0 => 0x44404050040040414004401004010041044100100000400140004000040140454400404044014040000404100400440104410010000040014040400004014045
  | 1 => 0x40006040000028200000002000442000400020204040082000004020404460204040200040402800000040200040400040002020404008600000400040446
  | 2 => 0x4404000440040414004400004000045044000004000400140040000440040400400400044004440000400000000400104400000000040014044000044004040
  | 3 => 0x40002000000020000000400000400000400020004040400000004000404000004040200040402000000040000040400040002000404040000000400040400
  | 4 => 0x4400040040000404004000004000000044000040000000040040000440000000400004044000000000400000000000004400004000000004004000044000000
  | 5 => 0x400000000000000000000000000000004000400000000040000000000000000000000000400000000000000000400000400040000
  | 6 => 0x400000000000404000000000000000004000000000000040000000000000000000000000000040000000000000000000400000000000004000000000000000
  | 7 => 0x400000000000000000000000000000000000400000000000000000000000000040000
  | 8 => 0x808000000000000000000000000000000080000000000000000000000000000080000000000000000000000000000000008000000000000000
  | 9 => 0x100000000000000000000000000000000
  | 10 => 0x20000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000
  | 11 => 0x80000000000000000000000000000000000000000000000000000000000000008000000000000000000000000
  | 12 => 0x2000000000000000000000000000000000000000000000
  | 13 => 0x0
  | 14 => 0x0
  | 15 => 0x0
  | 16 => 0x0
  | 17 => 0x0
  | 18 => 0x4040100140041040414410044004014400400101400410004104100440040140400010044000114001440000400400040040014140041000400410044004014
  | 19 => 0x200424040084048080400404408480442004a04400000484800024044004844420040404000484c080402004408004042004a044000004840000240440048440
  | 20 => 0x4410550040000414440001144050451044105504000000044400411440104104401014404010440044004114004001104410510400100004040041044010410
  | 21 => 0xc0020404020484068202240402048400840004000204040486002404020484044200040406008402800224000204040484000402020404048600240402048404
  | _ => 0

def upper (r : Nat) := mask r ||| extra r

def allows (r z : Nat) :=
  decide (z%2^27=low r) && (upper r).testBit (z/2^27%512)

def wide (t z : Nat) := allows (t%22) z

theorem admitWide (h : mode t x=true) : wide t x=true := by
  unfold mode accepts at h
  unfold wide allows upper
  rw [Nat.testBit_or,((Bool.and_eq_true _ _).mp h).2,Bool.true_or]
  exact (Bool.and_eq_true _ _).mpr ⟨((Bool.and_eq_true _ _).mp h).1,rfl⟩

private def tests (r : Nat) :=
  ∀ i : Fin 512, (upper r).testBit i.val=true →
    wide (r+1) (tick r (low r+2^27*i.val))=true ∧
    wide (r+1) (tick r (low r+2^27*i.val+2^36))=true

set_option maxHeartbeats 10000000 in
private theorem tested : ∀r : Fin 22,tests r.val := by
  unfold tests
  decide +kernel

theorem sameWide (e : x%2^36=y%2^36) (r : Nat) : wide r x=wide r y := by
  rw [wide,wide,allows,allows,show x%2^27=y%2^27 by omega,
    show x/2^27%512=y/2^27%512 by omega]

theorem nextWide (h : wide t x=true) : wide (t+1) (tick t x)=true := by
  let r := t%22
  let i : Fin 512 := ⟨x/2^27%512,by omega⟩
  have e : x%2^27=low r ∧ (upper r).testBit i.val=true := by
    simpa only [wide,allows,Bool.and_eq_true,decide_eq_true_eq] using h
  have g := tested ⟨r,by unfold r;omega⟩ i e.2
  change wide (r+1) (tick r (low r+2^27*i.val))=true ∧
    wide (r+1) (tick r (low r+2^27*i.val+2^36))=true at g
  have a : tick t x=tick r x := by unfold tick drive r;rw [show t%22%11=t%11 by omega]
  have b (z : Nat) : wide (t+1) z=wide (r+1) z := by
    unfold wide r;rw [show (t%22+1)%22=(t+1)%22 by omega]
  rw [a,b]
  have branches : x%2^37=(low r+2^27*i.val)%2^37 ∨
      x%2^37=(low r+2^27*i.val+2^36)%2^37 := by dsimp only [i];omega
  rcases branches with q|q
  · exact (sameWide (crop q r) _).trans g.1
  exact (sameWide (crop q r) _).trans g.2

theorem readWide (h : wide t x=true) : x.testBit 0=tone t := by
  have a := (Bool.and_eq_true _ _).mp h
  have f : x%2^27=low (t%22) := of_decide_eq_true a.1
  have g : ∀r : Fin 22,(low r.val).testBit 0=tone r.val := by decide +kernel
  have q := g ⟨t%22,by omega⟩
  change (low (t%22)).testBit 0=tone (t%22) at q
  rw [←f,Nat.testBit_mod_two_pow,tone,Nat.mod_mod] at q
  exact q

end Rule30.TideKernel.Watch
