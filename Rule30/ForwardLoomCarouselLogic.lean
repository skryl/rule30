import Rule30.ForwardLoomCarouselGate

/-! A reversible input circuit leaves two arbitrary live operands alone
and toggles the third. Two involutions realize a conjunction. Their
product squared flips exactly the low bit. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly

def ask : Bool → Code
  | true => keys "00200010020000001002200010020000000"
  | false => keys "000002200010022000100220001000000"
def swap := keys "000002000100000000220001002000100000000220001000000"
def mix := keys "00000222220001002222000100200020000000"
def unmix := keys "0000000010020001002000200010010020000000"

def Raises (s : Code) (d : Bool) := ∀a b c : Bool,
  apply s (entry (bits a b c))=entry (bits a b (c ^^ d))

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem askCost : ∀d : Bool,cost (ask d)=57 := by decide +kernel
theorem swapCost : cost swap=79 := by decide +kernel
theorem mixCost : cost mix=68 := by decide +kernel
theorem unmixCost : cost unmix=64 := by decide +kernel

theorem asked : ∀d : Bool,Raises (ask d) d := by unfold Raises;decide +kernel

theorem swapped : ∀a b c : Bool,
    apply swap (entry (bits a b c))=entry (bits c b a) := by decide +kernel
theorem mixed : ∀a b c : Bool,
    apply mix (entry (bits a b c))=entry (bits a (c ^^ (a && b)) b) := by decide +kernel
theorem unmixed : ∀a b c : Bool,
    apply unmix (entry (bits a b c))=entry (bits a c (b ^^ (a && c))) := by decide +kernel

def twist (s t : Code) := swap ++ s ++ swap ++ mix ++ t ++ unmix
def both (s t : Code) := twist s t ++ twist s t

variable {s t : Code} {u v : Bool}

theorem Raises.parity (g : Raises s u) (h : Raises t v) : Raises (s++t) (u ^^ v) := by
  intro a b c
  rw [apply.add,g _ _ _,h _ _ _,Bool.xor_assoc]

theorem twisted (g : Raises s u) (h : Raises t v) (a b c : Bool) :
    apply (twist s t) (entry (bits a b c))=
      entry (bits (a ^^ u) (b ^^ v) (c ^^ ((a ^^ u) && v))) := by
  rw [twist,apply.add,apply.add,apply.add,apply.add,apply.add,
    swapped _ _ _,g _ _ _,swapped _ _ _,mixed _ _ _,h _ _ _,unmixed _ _ _]
  have z : ∀a b c v : Bool,((c ^^ (a && b)) ^^ (a && (b ^^ v)))=(c ^^ (a && v)) := by decide
  rw [z]

theorem Raises.product (g : Raises s u) (h : Raises t v) : Raises (both s t) (u && v) := by
  intro a b c
  rw [both,apply.add,twisted g h,twisted g h]
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

theorem bothCost (s t : Code) : cost (both s t)=2*(290+cost s+cost t) := by
  simp only [both,twist,cost.add,swapCost,mixCost,unmixCost]
  omega

end Rule30.ForwardLoom.Carousel
