import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerialCarry

/-!
An incoming-carry bit and two independent operand bits control a real
carry operation, followed by a fresh multiplier. All projections are
positive. The last variable has three copies. The carry input uses
complement coding because the physical register holds x, hence the
incoming carry is !x. No launch bit mixes two variables.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial.Ripple
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000

variable (x u v g : Bool) (z : Nat)

def patch := 592754626791698+4*x.toNat+2^25*u.toNat+2^26*v.toNat+385*2^39*g.toNat
def word := join 1 300 (patch x u v g) z

theorem positive (i : Int) :
    pre (word x u v g z) i=
      if i=2 then x else if i=25 then u else if i=26 then v
      else if i=39 ∨ i=46 ∨ i=47 then g else pre (word false false false false z) i := by
  by_cases l : i<0
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp only [pre,Loop.boot,Loop.launch,if_pos l]
  rw [word,word,installed _ _ _ _ (by omega),installed _ _ _ _ (by omega)]
  by_cases b : i<300
  · rw [fixPrefix 300 _ _ _ (by omega),fixPrefix 300 _ _ _ (by omega)]
    have e : ∀x u v g,∀i : Fin 300,(patch x u v g).testBit i.val=
        if i.val=2 then x else if i.val=25 then u else if i.val=26 then v
        else if i.val=39 ∨ i.val=46 ∨ i.val=47 then g
        else (patch false false false false).testBit i.val := by decide +kernel
    have a := e x u v g ⟨i.toNat,by omega⟩
    simp only [show (i.toNat=2)=(i=2) from propext (by omega),
      show (i.toNat=25)=(i=25) from propext (by omega),
      show (i.toNat=26)=(i=26) from propext (by omega),
      show (i.toNat=39)=(i=39) from propext (by omega),
      show (i.toNat=46)=(i=46) from propext (by omega),
      show (i.toNat=47)=(i=47) from propext (by omega)] at a
    exact a
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem start : (state x).Holds (round (word x u v g z)) := by
  apply loaded _ _ (by decide)
  unfold Band.Holds
  cases x <;> cases u <;> cases v <;> cases g <;> decide +kernel

theorem generated :
    let w := word x u v g z
    Receives w 0 u v ∧ operand w 2=g := by
  dsimp only [Receives,operand,word]
  rw [limited _ _ 0 (by decide),limited _ _ 1 (by decide),limited _ _ 2 (by decide)]
  cases x <;> cases u <;> cases v <;> cases g <;> decide +kernel

theorem execute :
    let w := word x u v g z
    mark w 0=x ∧ mark w 1=(!x && (u || v)) ∧
    mark w 2= !carry u v (!x) ∧ mark w 3=(carry u v (!x) && g) := by
  have a := start x u v g z
  obtain ⟨h,b⟩ := generated x u v g z
  have o : mark (word x u v g z) 0=x := entryProduct a
  have e := step a h
  unfold bit at e
  rw [o] at e
  have c := congrArg Bool.not e.2
  rw [Bool.not_not] at c
  have d := next a 2
  rw [b,e.2] at d
  exact ⟨o,e.1,c,d⟩

theorem physical :
    let r := pre (word x u v g z)
    Rule30.run r 16 1=x ∧ Rule30.run r 144 (-15)=(!x && (u || v)) ∧
    Rule30.run r 272 (-31)= !carry u v (!x) ∧
    Rule30.run r 400 (-47)=(carry u v (!x) && g) :=
  execute x u v g z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial.Ripple
