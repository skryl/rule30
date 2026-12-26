import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchCode
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineOne

/-! Interpret the checked finite words as actual marker
comparisons on every row with this eastern suffix. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


open Spine (Mark Frame Valid Field)

def Holds (x : Row) (p q a b e : Bool) := Suffix x 0 (-33) (code p q a b e)

def board (p q a b e : Bool) := Drive.install (fun _ => false) (-33) (code p q a b e)

variable {x : Row} {u t k : Nat} {p q a b e : Bool}

theorem loaded (p q a b e : Bool) : Holds (board p q a b e) p q a b e :=
  Drive.load _ _ _

theorem mark (h : Suffix x 0 (-33) u) (z : diff u t >>> k = 1) :
    Mark x t (-33+↑k) := by
  have f (i : Nat) :
      (right x t (-33+↑(k+i:Nat)) ^^ x (-33+↑(k+i:Nat)))=(1:Nat).testBit i := by
    rw [←z,Nat.testBit_shiftRight,diff,Nat.testBit_xor,←h.after t (k+i),
      ←h (k+i),Nat.zero_add,same,start]
  constructor
  · intro i l
    let n := (i+33-↑k).toNat
    have y := f n
    have v : (1:Nat).testBit n=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1<2^1)
        (Nat.pow_le_pow_right (by decide) (by unfold n;omega)))
    rw [v,show (-33:Int)+↑(k+n:Nat)=i by unfold n;omega] at y
    exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ y
  have w := f 0
  rw [Nat.add_zero,Nat.testBit_one_zero] at w
  exact (show ∀a b : Bool,(a ^^ b)=true → a=(!b) by decide) _ _ w

structure Facts (x : Row) (p q a b e : Bool) : Prop where
  first : Mark x 64 (-15)
  second : Mark x 128 (-16)
  chosen : Mark x 2048 (addr (command p q))
  high : right x 2048 (-29)=(a ^^ command p q)
  low : right x 2048 (-32)=(b ^^ !command p q)
  result : right x 2240 (-33)=(e ^^ select (command p q) a b)

theorem facts (h : Holds x p q a b e) : Facts x p q a b e := by
  have z := verified p q a b e
  simp only [works,Bool.and_eq_true,beq_iff_eq] at z
  obtain ⟨⟨⟨⟨⟨g,d⟩,v⟩,m⟩,n⟩,w⟩ := z
  refine ⟨mark h g,mark h d,?_,?_,?_,?_⟩
  · rw [show addr (command p q)= -33+↑(pin (command p q)) by
      cases command p q <;> rfl]
    exact mark h v
  · rw [←same]
    exact (Suffix.after h 2048 4).trans m
  · rw [←same]
    exact (Suffix.after h 2048 1).trans n
  rw [←same]
  exact (Suffix.after h 2240 0).trans w

structure Pins (x : Row) (p q a b e : Bool) : Prop where
  first : x (-15)=p
  second : x (-16)=q
  zero : x (-14)=false
  high : x (-29)=a
  low : x (-32)=b
  guardHigh : x (-28)=false
  guardLow : x (-31)=false
  out : x (-33)=e
  top : x 0=true
  east : Spine.emptyEast x 0

theorem pins (h : Holds x p q a b e) : Pins x p q a b e := by
  have v (i : Nat) : x (-33+↑i)=(code p q a b e).testBit i :=
    (start x _).symm.trans (h i)
  obtain ⟨l,r,s,g,d,h',z,m,n,q'⟩ := literal p q a b e
  refine ⟨(v 18).trans g,(v 17).trans d,(v 19).trans s,(v 4).trans z,(v 1).trans n,
    (v 5).trans h',(v 2).trans m,(v 0).trans q',(v 33).trans r,?_⟩
  intro i k
  have w := v (i+33).toNat
  rw [show (-33:Int)+↑(i+33).toNat=i by omega] at w
  exact w.trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
    (Nat.pow_le_pow_right (by decide) (by omega))))

theorem Holds.clock (h : Holds x p q a b e) : Clock x 64 :=
  ⟨by decide,by decide,(facts h).first.same⟩

theorem Holds.beacon (h : Holds x p q a b e) : Flow.Beacon x 0 := by
  apply Flow.inherits (i:=0) Spine.oneBeacon _ (by decide)
  intro i l
  by_cases z : i=0
  · rw [z,(pins h).top]
    rfl
  rw [(pins h).east _ (by omega),Spine.oneEast _ (by omega)]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
