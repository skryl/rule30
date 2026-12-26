import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicBranch

/-!
The same fixed 346635 cycle admits a four-input launch. One positive
site per input suffices. A higher suffix is unrestricted. The full
NAND command bytes in rounds one and two are independent of the
fourth input. In round three this input can change just the data
pin at offset five.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return.Four
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 18000000

def raw (c d e f : Bool) :=
  0x124998664d5 + 2^5*c.toNat + 2^11*d.toNat + 2^29*e.toNat + 2^52*f.toNat
def input (c d e f : Bool) (v : Nat) := join 1 113 (raw c d e f) v

theorem projection (c d e f : Bool) (v i : Nat) :
    row (input c d e f v) (↑i)=
      if i=5 then c else if i=11 then d else if i=29 then e else if i=52 then f
      else row (input false false false false v) (↑i) := by
  have h (w : Nat) : row w (↑i)=w.testBit i := by
    have z := field w 0 i
    simp only [pin,Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.sub_zero,Int.zero_add] at z
    exact z
  rw [h,h,input,input]
  by_cases l : i<113
  · rw [fixPrefix _ _ _ i l,fixPrefix _ _ _ i l]
    have m : ∀c d e f,∀j : Fin 113,(raw c d e f).testBit j.val=
        if j.val=5 then c else if j.val=11 then d else if j.val=29 then e else if j.val=52 then f
        else (raw false false false false).testBit j.val := by decide +kernel
    exact m c d e f ⟨i,l⟩
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem localTape (t : Nat) {n w v : Nat} (h : SameLow (n+7*t) w v) :
    SameLow n (tape w t) (tape v t) := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih =>
    rw [show n+7*(t+1)=n+7+7*t by omega] at h
    rw [tape,tape,Loop.trace,Loop.compute_end,Loop.compute_end]
    exact stepLocal _ (ih h)

theorem readAt (c d e f : Bool) (v t i : Nat) (h : i+7*t<113) :
    pin (input c d e f v) t i=(tape (raw c d e f) t).testBit i := by
  have l : SameLow (i+1+7*t) (input c d e f v) (raw c d e f) :=
    fun j a => fixPrefix _ _ _ j (by omega)
  rw [field]
  exact localTape t l i (by omega)

def pairOne (c d : Bool) := Clock.sample c d
def pairTwo (c d e : Bool) :=
  if c && d then (if e then 96 else 183) else if d then 235 else 171
def pairThree (c d e f : Bool) :=
  if c && d && e then (if f then 192 else 224)
  else if !c && d then 22 else if c && d then 182 else 86

theorem tables : ∀c d e f,
    let w := raw c d e f
    tape w 3%256=pairOne c d ∧ tape w 9%256=pairTwo c d e ∧
    tape w 15%256=pairThree c d e f := by
  decide +kernel

theorem ports (c d e f : Bool) (v i : Nat) (l : i<8) :
    let w := input c d e f v
    pin w 3 i=(pairOne c d).testBit i ∧ pin w 9 i=(pairTwo c d e).testBit i ∧
    pin w 15 i=(pairThree c d e f).testBit i := by
  obtain ⟨a,b,r⟩ := tables c d e f
  dsimp only
  rw [readAt _ _ _ _ _ _ i (by omega),readAt _ _ _ _ _ _ i (by omega),
    readAt _ _ _ _ _ _ i (by omega),←a,←b,←r,low _ _ l,low _ _ l,low _ _ l]
  exact ⟨rfl,rfl,rfl⟩

theorem isolated (v i : Nat) (l : i<8) :
    let signal (f : Bool) := pin (input true true true f v) 15 i
    signal true=if i=5 then !signal false else signal false := by
  dsimp only
  rw [(ports _ _ _ _ _ _ l).2.2,(ports _ _ _ false _ _ l).2.2]
  exact (by decide +kernel : ∀i : Fin 8,(192:Nat).testBit i.val=
    if i.val=5 then !(224:Nat).testBit i.val else (224:Nat).testBit i.val) ⟨i,l⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return.Four
