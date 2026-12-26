import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicFourRun

/-!
Five positive input cells and four successive rounds of 346635.
The last operand leaves the entire fourth mux byte unchanged.
The final NAND-mode command accepts or masks this operand according
to the earlier computation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return.Fifth
open Plan.Packed
open Four (round)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 28000000

def raw (c d e f g : Bool) :=
  0x1fce18998664d5 + 2^5*c.toNat + 2^11*d.toNat + 2^29*e.toNat + 2^38*f.toNat + 2^63*g.toNat
def input (c d e f g : Bool) (v : Nat) := join 1 155 (raw c d e f g) v

theorem projection (c d e f g : Bool) (v i : Nat) :
    (input c d e f g v).testBit i=
      if i=5 then c else if i=11 then d else if i=29 then e else if i=38 then f
      else if i=63 then g else (input false false false false false v).testBit i := by
  by_cases l : i<155
  · rw [input,input,fixPrefix _ _ _ i l,fixPrefix _ _ _ i l]
    have m : ∀c d e f g,∀j : Fin 155,(raw c d e f g).testBit j.val=
        if j.val=5 then c else if j.val=11 then d else if j.val=29 then e else if j.val=38 then f
        else if j.val=63 then g else (raw false false false false false).testBit j.val := by
      decide +kernel
    exact m c d e f g ⟨i,l⟩
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    input,input,suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

def third (w : Nat) := round (round (result w))

theorem table : ∀c d e f g,
    let w := raw c d e f g
    (result w).testBit 0=nand c d ∧ (round (result w)).testBit 0=(c && d && e) ∧
    (third w).testBit 0=(!(c && d && e && f)) ∧
    (round (third w)).testBit 0=(c && d && e && !(f && g)) ∧
    again (third w)%256=again (third (raw c d e f false))%256 := by
  decide +kernel

theorem step (w : Nat) : tape w 16=third w ∧ tape w 20=again (third w) ∧
    tape w 22=round (third w) := by
  have t : tape w 16=third w := by rw [Four.later,Four.second];rfl
  exact ⟨t,(incoming w 2).trans (congrArg again t),(Four.nextRound w 2).trans (congrArg round t)⟩

theorem readAt (c d e f g : Bool) (v t i : Nat) (h : i+7*t<155) :
    pin (input c d e f g v) t i=(tape (raw c d e f g) t).testBit i := by
  have l : SameLow (i+1+7*t) (input c d e f g v) (raw c d e f g) :=
    fun j a => fixPrefix _ _ _ j (by omega)
  rw [field]
  exact Four.localTape t l i (by omega)

theorem delayed (c d e f : Bool) (v i : Nat) (h : i<8) :
    pin (input c d e f true v) 20 i=pin (input c d e f false v) 20 i := by
  rw [readAt _ _ _ _ _ _ _ i (by omega),readAt _ _ _ _ _ _ _ i (by omega),
    (step _).2.1,(step _).2.1,←low _ i h,←low (again (third (raw c d e f false))) i h,
    (table c d e f true).2.2.2.2]

theorem cascade (c d e f g : Bool) (v : Nat) :
    let w := input c d e f g v
    pin w 4 0=nand c d ∧ pin w 10 0=(c && d && e) ∧
    pin w 16 0=(!(c && d && e && f)) ∧
    pin w 22 0=(pin w 10 0 && (pin w 16 0 || !g)) ∧
    pin w 22 0=(c && d && e && !(f && g)) := by
  dsimp only
  rw [readAt _ _ _ _ _ _ _ _ (by decide),readAt _ _ _ _ _ _ _ _ (by decide),
    readAt _ _ _ _ _ _ _ _ (by decide),readAt _ _ _ _ _ _ _ _ (by decide),
    context,Four.second,(step _).1,(step _).2.2]
  obtain ⟨a,b,r,t,_⟩ := table c d e f g
  rw [a,b,r,t]
  cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem kernel (g a : Bool) (v : Nat) :
    let w := input true true true true g v
    (round (port (tape w 16) a)).testBit 0=(a || !g) := by
  have h : SameLow 43 (tape (input true true true true g v) 16)
      (tape (raw true true true true g) 16) :=
    Four.localTape 16 (fixPrefix _ _ _)
  rw [(step (raw true true true true g)).1] at h
  have z : ∀g a,(round (port (third (raw true true true true g)) a)).testBit 0=(a || !g) := by
    decide +kernel
  exact (Four.roundLow (Four.portLow a h) 0 (by decide)).trans (z g a)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return.Fifth
