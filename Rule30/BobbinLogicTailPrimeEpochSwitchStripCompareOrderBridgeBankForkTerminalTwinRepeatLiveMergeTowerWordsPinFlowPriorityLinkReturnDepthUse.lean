import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthOrbit

/-! The first generated record in the active controller
is a marked memory cell in its own right. Its payload
selects an independent operation on the next site. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
set_option exponentiation.threshold 4000

def base := code false false true

def encode (m u x y : Bool) :=
  (base <<< 10) ||| (m.toNat <<< 3) ||| (u.toNat <<< 2) ||| (x.toNat <<< 1) ||| y.toNat

def step (m u x y : Bool) :=
  encode (!m) (u ^^ (!m)) (x ^^ u) (y ^^ m ^^ x)

def Entry (z : Row) (m u x y : Bool) := Frame z (-36) (encode m u x y)

def batch (m u x y : Nat) :=
  y ||| (x <<< 64) ||| (u <<< 128) ||| (m <<< 192) |||
  block 10 ||| block 11 ||| block 19 ||| block 27 ||| block 34 |||
  block 35 ||| block 38 ||| block 40 ||| block 41 ||| block 44 |||
  block 45 ||| block 46 ||| block 47 ||| block 48

def firstRow := batch 0xff00ff00ff00ff00 0xf0f0f0f0f0f0f0f0 0xcccccccccccccccc 0xaaaaaaaaaaaaaaaa
def lastRow := batch 0x00ff00ff00ff00ff 0xf00ff00ff00ff00f 0x3c3c3c3c3c3c3c3c 0x9966996699669966

def lane (m u x y : Bool) := 8*m.toNat+4*u.toNat+2*x.toNat+y.toNat

theorem fits : firstRow<2^(64*49) ∧ lastRow<2^(64*49) := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem closed : weave firstRow 8192=lastRow := by decide +kernel

theorem extract {r u x : Nat} (l : u<2^(64*49)) (p : x<2^49)
    (h : ∀i : Fin 49,u.testBit (64*i.val+r)=x.testBit i.val) : Lane r u x := by
  intro i
  by_cases v : i<49
  · exact h ⟨i,v⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
      (Nat.pow_le_pow_right (by decide) (by omega : 64*49≤64*i+r))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p
      (Nat.pow_le_pow_right (by decide) (by omega : 49≤i)))]

set_option maxHeartbeats 10000000 in
theorem fields : ∀m u x y : Bool,
    let i := lane m u x y
    let a := encode m u x y
    let b := step m u x y
    a<2^49 ∧ b<2^49 ∧
    (∀j : Fin 49,firstRow.testBit (64*j.val+i)=a.testBit j.val) ∧
    (∀j : Fin 49,lastRow.testBit (64*j.val+i)=b.testBit j.val) := by decide +kernel

theorem checked (m u x y : Bool) :
    travel (encode m u x y) 8192=step m u x y := by
  obtain ⟨p,q,r,s⟩ := fields m u x y
  have z := woven (extract fits.1 p r) 8192
  rw [closed] at z
  have w := extract fits.2 q s
  exact Nat.eq_of_testBit_eq (fun i => (z i).symm.trans (w i))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use
