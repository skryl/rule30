import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerial

/-!
An autonomous five-operation full adder. The three independently
variable positive sites are 2, 4, and 23. Any eastern continuation
from 600 onward is permitted. The first product masks f AND (u OR v).
The running result then masks the complement of the first product,
giving the complement of the carry. A third operation writes the
carry. The register contains the low bit two operations later.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

def pair (u v f : Bool) := (u ^^ v) && f
def carry (u v f : Bool) := (u && v) || pair u v f
def low (u v f : Bool) := (u ^^ v) ^^ f
def zero (u v f : Bool) := !(u || v || f)

namespace Add
variable (u v f : Bool) (z : Nat)

def patch := 5197710937819394+4*u.toNat+16*v.toNat+8388608*f.toNat
def word := join 1 600 (patch u v f) z

theorem positive (i : Int) :
    pre (word u v f z) i=
      if i=2 then u else if i=4 then v else if i=23 then f
      else pre (word false false false z) i := by
  by_cases l : i<0
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp only [pre,Loop.boot,Loop.launch,if_pos l]
  rw [word,word,installed _ _ _ _ (by omega),installed _ _ _ _ (by omega)]
  by_cases b : i<600
  · rw [fixPrefix 600 _ _ _ (by omega),fixPrefix 600 _ _ _ (by omega)]
    have e : ∀u v f,∀i : Fin 600,(patch u v f).testBit i.val=
        if i.val=2 then u else if i.val=4 then v else if i.val=23 then f
        else (patch false false false).testBit i.val := by decide +kernel
    have a := e u v f ⟨i.toNat,by omega⟩
    simp only [show (i.toNat=2)=(i=2) from propext (by omega),
      show (i.toNat=4)=(i=4) from propext (by omega),
      show (i.toNat=23)=(i=23) from propext (by omega)] at a
    exact a
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem start : (state (u && v)).Holds (round (word u v f z)) := by
  apply loaded _ _ (by decide)
  unfold Band.Holds
  cases u <;> cases v <;> cases f <;> decide +kernel

theorem readings :
    let w := word u v f z
    ports w 0=((u && v),pair u v f,(u && v && f)) ∧
    ports w 1=(pair u v f,!carry u v f,pair u v f) ∧
    ports w 2=(!carry u v f,carry u v f,false) ∧
    ports w 3=(carry u v f,zero u v f,false) ∧
    ports w 4=(zero u v f,low u v f,false) := by
  dsimp only [word]
  rw [limited _ _ 0 (by decide),limited _ _ 1 (by decide),limited _ _ 2 (by decide),
      limited _ _ 3 (by decide),limited _ _ 4 (by decide)]
  cases u <;> cases v <;> cases f <;> decide +kernel

theorem inputs :
    let w := word u v f z
    operand w 0=((u || v) && f) ∧ operand w 1= !(u && v) ∧
    operand w 2=carry u v f ∧ operand w 3=zero u v f ∧ operand w 4=low u v f := by
  obtain ⟨a,b,c,d,e⟩ := readings u v f z
  dsimp only [operand]
  rw [a,b,c,d,e]
  cases u <;> cases v <;> cases f <;> decide

end Add
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial
