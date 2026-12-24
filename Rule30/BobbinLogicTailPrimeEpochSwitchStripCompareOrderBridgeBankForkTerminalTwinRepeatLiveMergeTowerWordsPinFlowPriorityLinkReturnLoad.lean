import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnReuse

/-! Three additional independent bits D,E,F sit immediately
west of C. The program bits A,B choose which signals drive
the additional target F. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return

def drive (a b c d e : Bool) :=
  if a then (if b then e else !c) else (if b then false else c && d)

def extra (a b c d e f : Bool) :=
  f.toNat ||| (e.toNat <<< 1) ||| (d.toNat <<< 2) ||| (code a b c <<< 3)

def Full (x : Row) (a b c d e f : Bool) :=
  Frame x (-29) (extra a b c d e f)

set_option maxHeartbeats 90000000 in
theorem table : ∀a b c d e f : Bool,travel (extra a b c d e f) 4096=
    extra a b (next a b c) (d ^^ (a == b)) (next a b e) (f ^^ drive a b c d e) := by
  decide +kernel

theorem splitLow : ∀a b c d e f : Bool,
    let u := extra a b c d e f
    u.testBit 0=f ∧ u.testBit 1=e ∧ u.testBit 2=d ∧ u >>> 3=code a b c := by
  decide +kernel

variable {x : Row} {a b c d e f : Bool}

theorem ready (h : Full x a b c d e f) : Ready x a b c := by
  intro i
  rw [← (splitLow a b c d e f).2.2.2,Nat.testBit_shiftRight,
    show -26+↑i= -29+↑(3+i:Nat) by omega,h]

theorem pins (h : Full x a b c d e f) :
    x (-26)=c ∧ x (-27)=d ∧ x (-28)=e ∧ x (-29)=f := by
  obtain ⟨p,q,r,_⟩ := splitLow a b c d e f
  exact ⟨data (ready h),(h 2).trans r,(h 1).trans q,(h 0).trans p⟩

theorem advance (h : Full x a b c d e f) :
    Full (Bridge.east x 4096) a b (next a b c) (d ^^ (a == b))
      (next a b e) (f ^^ drive a b c d e) := by
  unfold Full
  rw [← table]
  exact flow h 4096

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return
