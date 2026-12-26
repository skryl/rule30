import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineStable
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchClock
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchFacts

/-! At tick 129 the actual transferred high-rank result selects
one of two independent registers. Exactly that register flips
at tick 2048. Its value enters another CNOT, then tick 2240
reports the selected input XOR a fifth literal on a fixed ray.
Every one of these events recurs at a fixed stride. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


open Spine (Mark Field)

def address (x : Row) (t : Nat) := right x (t+129) (-16)
def chosen (x : Row) (t : Nat) := addr (address x t)
def stored (x : Row) (t : Nat) := right x (t+2048) (chosen x t)
def answer (x : Row) (t : Nat) := right x (t+2240) (-33)

structure Round (x : Row) (t : Nat) (p q a b e : Bool) : Prop where
  left : right x (t+128) (-15)=p
  inverted : right x (t+128) (-16)=(!q)
  form : Move x (-15) (t+128) (t+129)
  control : address x t=command p q
  first : right x (t+2048) (-29)=(a ^^ address x t)
  second : right x (t+2048) (-32)=(b ^^ !address x t)
  value : stored x t=(!select (address x t) a b)
  sent : Move x (chosen x t) (t+2048) (t+2049)
  read : answer x t=(e ^^ select (address x t) a b)
  readChanged : answer x t=(e ^^ !stored x t)
  next : right x (t+2241) (-35)=
    (right x (t+2240) (-35) ^^ (right x (t+2240) (-34) || answer x t))

variable {x : Row} {t : Nat} {p q a b e : Bool}

theorem cycle (h : Holds x p q a b e) : Cycle x (-33) 8192 := by
  have v := Suffix.after h 8192
  rw [returns,Nat.zero_add] at v
  intro i l
  have z := v (i+33).toNat
  rw [←h,show (-33:Int)+↑(i+33).toNat=i by omega,same,start] at z
  exact z

theorem reset (h : Holds x p q a b e) (m : Nat) :
    Holds (right x (8192*m)) p q a b e := by
  intro i
  rw [start,(cycle h).times m _ (by omega),←start x, h]

theorem active (h : Holds (right x t) p q a b e) : Round x t p q a b e := by
  have z := facts h
  have u := pins h
  have y : right x (t+128) (-15)=p := by
    rw [Switch.Register.add,z.second.same _ (by decide),u.first]
  have d : right x (t+128) (-16)=(!q) := by
    rw [Switch.Register.add,z.second.diff,u.second]
  have f : Move x (-15) (t+128) (t+129) := by
    apply low
    rw [same,Switch.Register.add,z.second.same _ (by decide)]
    exact u.zero
  have c : address x t=command p q := by
    have l := f.handed
    rw [same,same,same,y,show (-15:Int)-1= -16 by decide,d] at l
    exact l
  have g : right x (t+2048) (-29)=(a ^^ address x t) := by
    rw [Switch.Register.add,z.high,c]
  have v : right x (t+2048) (-32)=(b ^^ !address x t) := by
    rw [Switch.Register.add,z.low,c]
  have b₁ : stored x t=(!select (address x t) a b) := by
    rw [stored,chosen]
    cases r : address x t <;> simp only [addr,select,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true] <;> simp [g,v,r]
  have a₁ : answer x t=(e ^^ select (address x t) a b) := by
    rw [answer,Switch.Register.add,z.result,c]
  refine ⟨y,d,f,c,g,v,b₁,?_,a₁,?_,?_⟩
  · apply low
    rw [same,Switch.Register.add,chosen,c,z.chosen.same _ (Int.le_refl _)]
    cases command p q
    · exact u.guardLow
    exact u.guardHigh
  · rw [a₁,b₁,Bool.not_not]
  rw [show t+2241=t+2240+1 by omega,Switch.Register.advance]
  rfl

theorem periodic (h : Holds x p q a b e) (m : Nat) : Round x (8192*m) p q a b e :=
  active (reset h m)

theorem rank (h : Holds x p q a b e) {r : Nat → Bridge.Point}
    (v : Spine.Field x 64 r) (m : Nat) :
    Bridge.marker (r 0)= -15 ∧ Bridge.marker (r 1)= -16 ∧
    Bridge.marker (r 5)=chosen x (8192*m) := by
  have z := facts h
  rw [chosen,(periodic h m).control]
  exact ⟨(v.mark 0).unique z.first,(v.mark 1).unique z.second,(v.mark 5).unique z.chosen⟩

theorem held (h : Holds x p q a b e) (m t : Nat) :
    right x (2048+t) (chosen x (8192*m))=(!right x t (chosen x (8192*m))) := by
  rw [chosen,(periodic h m).control]
  exact (facts h).chosen.half t

theorem selected (h : Holds x p q a b e) (m n : Nat) :
    right x (2048*(2*n+1)) (chosen x (8192*m))=(!select (address x (8192*m)) a b) ∧
    right x (4096*n) (chosen x (8192*m))=select (address x (8192*m)) a b := by
  have v := (facts h).chosen
  have z : x (addr (command p q))=select (command p q) a b := by
    cases command p q
    · exact (pins h).low
    exact (pins h).high
  rw [chosen,(periodic h m).control,(v.odd n).diff,
    (show Cycle x (addr (command p q)) 4096 from v.same.double).times n _ (Int.le_refl _),z]
  exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
