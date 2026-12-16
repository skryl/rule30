import Rule30.FlareBeamCone

/-! One 24-bit witness per west phase and raw bit. Low nine bits specify the check time, then nine for the offset into the moving window, five for the wave or shield phase, and one for the outcome. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

set_option exponentiation.threshold 1024
def encoded : Nat := 0xdc1a02801c05801e05801e05802005802005802205241e069814002420069816002422061c2004242406182003242606242806addae1202805addce1addee1addee1ade0e1ade0e1ade2e1ade2e1ade4e1802409ade6e1802609802809802809802a09881600802c09881800881a0028160028180084320a84340a84340a84360ab41600b41800b41800b41a00b41a00b41c0080280db81e01802a0d802c0d802c0d802e0d802e0d80300d80300d80320d201602181400201802241c03201a02201c02add0dea41800add2deac742eadd4deadd6deadd6deadd8deadd8deaddade801a06d01600801c06801e06801e068020068020061416038022060c1401802406802606941600941800941800941a001c22051c2405182204182404202806242c07202a06202c06ade0e280220aade2e280240aade4e280260aade6e2ade8e2ade8e2adeae2841600841800841800841a00841a00881c01841c00841e0084340badccdb84360badcedb84380b843a0bb01800b01a00b01a00b01c00b81e02b42001b82002b82202802e0e801a0380300e801c0380320e801e0380340e80360e181601181801241e04242004a01600202003a01800a01a00ac762fac782fadd8dfaddadfaddadfaddcdfcc1600addedfcc1800cc1a00802007802207802207802407141804141a040c16020c1802901600901800901800901a00901a00901c00202807af137d202a07bc1600202c07bc1800202e0720300780240b80260b80260b80280b80280b802a0b801400801600801600801800801800201400801a00ad88bb801c00ad8abb801e00802000adcedcadd0dcadd0dcadd2dcac1a00802a0fac1c00802c0fac1e00ac2000b42202b42402801a04b82603801c04801e04801e04802004802004802204241e059c16002420059c1800242205242405202204202404add8e0addae0addae0addce0addce0addee0addee0ade0e0ade0e0ade2e08022088024088024088026088026088028088c16008c18008c18000016008c1a008430098c1c008432098c1e008c2000af157eaf177eb81600b81800b81800b81a0080260c80280c80280c802a0c802a0c802c0c801601802e0c801801801a01801a01801c01201601201801ad8abcad8cbcad8cbcad8ebcadd0dda81800add2dda81a00add4ddadd6dd802c10802e10802e10803010801a05
def outcomes : Nat := 0x3fa817fffe7ffff81ffff5f807fffffffff85fffe1faa7ff7fffffea1ffffdfffffe7fff

def send (p : Nat) (b : Bool) := outcomes.testBit (2*p+b.toNat)

structure Check where
  ticks : Nat
  skip : Nat
  age : Nat
  pulse : Bool

def entry (p : Nat) (b : Bool) : Check :=
  let v := encoded >>> (24*(2*p+b.toNat))
  ⟨v%512, (v >>> 9)%512, (v >>> 18)%32, v.testBit 23⟩

def Check.length (e : Check) := if e.pulse then 5 else 9
def Check.phaseAt (e : Check) := if e.pulse then phase e.age else 18+39*↑e.age
def Check.mask (e : Check) := if e.pulse then flight e.age else shield e.age
def Check.anchor (e : Check) (p : Int) := p-13+38*↑e.ticks
def Check.window (e : Check) (p : Int) (b : Bool) :=
  chase (p-13) (loaded p b) e.ticks

def Valid (p : Nat) (b : Bool) (e : Check) :=
  e.ticks≤382 ∧ e.skip+e.length≤400 ∧
  e.ticks+6≤e.skip ∧ e.skip≤e.ticks+19 ∧
  e.age<(if e.pulse then 26 else 11) ∧ e.pulse=send p b ∧
  (e.anchor p+↑e.skip)%143=e.phaseAt%143 ∧
  e.window p b%2^e.skip=prefixAt (e.anchor p) e.skip ∧
  e.mask.testBit ((e.window p b >>> e.skip)%2^e.length)=true

instance (p : Nat) (b : Bool) (e : Check) : Decidable (Valid p b e) := by
  unfold Valid
  infer_instance

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
private theorem part0 : ∀i : Fin 11,∀b : Bool,
    Valid (0+i.val) b (entry (0+i.val) b) := by decide +kernel

private theorem part1 : ∀i : Fin 11,∀b : Bool,
    Valid (11+i.val) b (entry (11+i.val) b) := by decide +kernel

private theorem part2 : ∀i : Fin 11,∀b : Bool,
    Valid (22+i.val) b (entry (22+i.val) b) := by decide +kernel

private theorem part3 : ∀i : Fin 11,∀b : Bool,
    Valid (33+i.val) b (entry (33+i.val) b) := by decide +kernel

private theorem part4 : ∀i : Fin 11,∀b : Bool,
    Valid (44+i.val) b (entry (44+i.val) b) := by decide +kernel

private theorem part5 : ∀i : Fin 11,∀b : Bool,
    Valid (55+i.val) b (entry (55+i.val) b) := by decide +kernel

private theorem part6 : ∀i : Fin 11,∀b : Bool,
    Valid (66+i.val) b (entry (66+i.val) b) := by decide +kernel

private theorem part7 : ∀i : Fin 11,∀b : Bool,
    Valid (77+i.val) b (entry (77+i.val) b) := by decide +kernel

private theorem part8 : ∀i : Fin 11,∀b : Bool,
    Valid (88+i.val) b (entry (88+i.val) b) := by decide +kernel

private theorem part9 : ∀i : Fin 11,∀b : Bool,
    Valid (99+i.val) b (entry (99+i.val) b) := by decide +kernel

private theorem part10 : ∀i : Fin 11,∀b : Bool,
    Valid (110+i.val) b (entry (110+i.val) b) := by decide +kernel

private theorem part11 : ∀i : Fin 11,∀b : Bool,
    Valid (121+i.val) b (entry (121+i.val) b) := by decide +kernel

private theorem part12 : ∀i : Fin 11,∀b : Bool,
    Valid (132+i.val) b (entry (132+i.val) b) := by decide +kernel

theorem tested (p : Fin 143) (b : Bool) : Valid p.val b (entry p.val b) := by
  let i : Fin 11 := ⟨p.val%11,by omega⟩
  have m : p.val%11=i.val := rfl
  rcases (show p.val=0+i.val ∨ p.val=11+i.val ∨ p.val=22+i.val ∨ p.val=33+i.val ∨ p.val=44+i.val ∨ p.val=55+i.val ∨ p.val=66+i.val ∨ p.val=77+i.val ∨ p.val=88+i.val ∨ p.val=99+i.val ∨ p.val=110+i.val ∨ p.val=121+i.val ∨ p.val=132+i.val by omega) with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12
  · rw [h0];exact part0 i b
  · rw [h1];exact part1 i b
  · rw [h2];exact part2 i b
  · rw [h3];exact part3 i b
  · rw [h4];exact part4 i b
  · rw [h5];exact part5 i b
  · rw [h6];exact part6 i b
  · rw [h7];exact part7 i b
  · rw [h8];exact part8 i b
  · rw [h9];exact part9 i b
  · rw [h10];exact part10 i b
  · rw [h11];exact part11 i b
  · rw [h12];exact part12 i b

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
