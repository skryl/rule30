import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerialCarry

/-!
The two-bit carry launch. x, u, v each have one positive copy.
The two higher operands g and h have four and three copies. No
site depends on more than one input. Every cell from 512 onward
is arbitrary. The same gate law continues afterwards.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial.Two
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 28000000

variable (x u v g h : Bool) (z : Nat)

def patch := 1219172207560978+4*x.toNat+2^21*u.toNat+2^28*v.toNat+
    18889540276056804556800*g.toNat+157625986957967360*h.toNat

def word := join 1 512 (patch x u v g h) z

def replace (i : Nat) (a : Bool) :=
  if i=2 then x else if i=21 then u else if i=28 then v
  else if i=45 ∨ i=51 ∨ i=56 ∨ i=74 then g
  else if i=52 ∨ i=53 ∨ i=57 then h else a

theorem width : patch x u v g h < 2^75 := by
  cases x <;> cases u <;> cases v <;> cases g <;> cases h <;> decide +kernel

theorem projection (i : Nat) :
    (word x u v g h z).testBit i=
    replace x u v g h i ((word false false false false false z).testBit i) := by
  by_cases b : i<75
  · rw [word,word,fixPrefix 512 _ _ _ (by omega),fixPrefix 512 _ _ _ (by omega)]
    have e : ∀x u v g h,∀i : Fin 75,(patch x u v g h).testBit i.val=
        replace x u v g h i.val ((patch false false false false false).testBit i.val) :=
      by decide +kernel
    exact e x u v g h ⟨i,b⟩
  rw [replace,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),word,word]
  by_cases l : i<512
  · have t (a b c d e : Bool) : (patch a b c d e).testBit i=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width a b c d e)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [fixPrefix 512 _ _ _ l,fixPrefix 512 _ _ _ l,t,t]
  rw [suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem positive (i : Int) :
    pre (word x u v g h z) i=
      replace x u v g h i.toNat (pre (word false false false false false z) i) := by
  by_cases l : i<0
  · rw [show i.toNat=0 by omega]
    simp only [replace,pre,Loop.boot,Loop.launch,if_pos l]
    rfl
  rw [word,word,installed _ _ _ _ (by omega),installed _ _ _ _ (by omega)]
  exact projection x u v g h z _

theorem start : (state x).Holds (round (word x u v g h z)) := by
  apply loaded _ _ (by decide)
  unfold Band.Holds
  cases x <;> cases u <;> cases v <;> cases g <;> cases h <;> decide +kernel

def middle := decide ((!x).toNat+u.toNat+v.toNat=2) && (g || h)

def last := if g then
    !h && (!carry u v (!x) || (!x && u && !v))
  else !h || !carry u v (!x) || (!x && !u && v)

theorem generated :
    let w := word x u v g h z
    Receives w 0 u v ∧ operand w 2=middle x u v g h ∧ operand w 3=last x u v g h := by
  dsimp only [Receives,operand,word]
  rw [limited _ _ 0 (by decide),limited _ _ 1 (by decide),limited _ _ 2 (by decide),
    limited _ _ 3 (by decide)]
  cases x <;> cases u <;> cases v <;> cases g <;> cases h <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial.Two
