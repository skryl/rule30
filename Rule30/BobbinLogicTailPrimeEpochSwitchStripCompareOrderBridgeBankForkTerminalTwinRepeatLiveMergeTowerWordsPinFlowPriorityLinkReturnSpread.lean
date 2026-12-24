import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnReuse

/-! Check sixty-four evolutions in parallel inside the kernel.
Lane r of site i occupies bit 64*i+r. The only arithmetic
on packed states is Boolean, so lanes never interact. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
set_option exponentiation.threshold 4000

def weave (u : Nat) : Nat → Nat
  | 0 => u
  | t+1 =>
    let v := weave u t
    v ^^^ ((v >>> 64) ||| (v >>> 128))

def Lane (r u x : Nat) := ∀i : Nat,u.testBit (64*i+r)=x.testBit i

theorem woven {r u x : Nat} (h : Lane r u x) (t : Nat) :
    Lane r (weave u t) (travel x t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i
    rw [weave,travel,delta,Nat.testBit_xor,Nat.testBit_xor,
      Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,ih,
      show 64+(64*i+r)=64*(1+i)+r by omega,
      show 128+(64*i+r)=64*(2+i)+r by omega,ih,ih]

theorem extract {r u x : Nat} (l : u<2^(64*42)) (p : x<2^42)
    (h : ∀i : Fin 42,u.testBit (64*i.val+r)=x.testBit i.val) : Lane r u x := by
  intro i
  by_cases v : i<42
  · exact h ⟨i,v⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
      (Nat.pow_le_pow_right (by decide) (by omega : 64*42≤64*i+r))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p
      (Nat.pow_le_pow_right (by decide) (by omega : 42≤i)))]

def block (i : Nat) := 0xffffffffffffffff <<< (64*i)

def template (c d e f : Nat) :=
  f ||| (e <<< (64*1)) ||| (d <<< (64*2)) ||| (c <<< (64*3)) |||
  (0xffff0000ffff0000 <<< (64*11)) ||| (0xffffffff00000000 <<< (64*19)) |||
  block 4 ||| block 12 ||| block 20 ||| block 27 ||| block 28 |||
  block 31 ||| block 33 ||| block 34 ||| block 37 ||| block 38 |||
  block 39 ||| block 40 ||| block 41

def before := template 0xff00ff00ff00ff00 0xf0f0f0f0f0f0f0f0 0xcccccccccccccccc 0xaaaaaaaaaaaaaaaa
def after := template 0xff00ff00ff0000ff 0x0f0ff0f0f0f00f0f 0xcccccccccccc3333 0x6666aa55aaaa5aaa

theorem fits : before<2^(64*42) ∧ after<2^(64*42) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem sweep : weave before 4096=after := by decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
