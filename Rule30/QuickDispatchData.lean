import Rule30.QuickDispatch
import Rule30.QuickProgram

/-!
All 256 ordered pairs of truth tables. Two raw operand cells are
followed by a fifteen-bit program. Each kernel check includes all
four assignments and tests that no earlier selected marker fired.
-/
namespace Rule30.Quick.Dispatch
open Return (Safe resume)

def table (h : Fin 16) : Nat :=
  match h.val with
  | 0 => 0x04642048013808700443ad847002050264087427f80e801e4077c07983e8
  | 1 => 0x082404f407b81db07440e4846d879f04a6077409f01f3042608cc02288b3
  | 2 => 0x021a128c07c011b02760ef404584070430130001c81de0fb823c81228049
  | 3 => 0x0790255c215838900fa421c0118099007a11147a980090fbe041c09483f3
  | 4 => 0x1cfa100c11d838807c03e1c07f8135003a01200428428038408348b18073
  | 5 => 0x104c07284b0072f07aa42fc09781d70210039411283b3090a3f4c0828083
  | 6 => 0x04f8027039800eb00783c000e381f5004001e01cc84b804ae208008800f9
  | 7 => 0x046e040013c914803fa24f843582691fae04c073c871909aa1cf50e48209
  | 8 => 0x0114039846580e7023e07204a5875f020403a81188043011c003807080f4
  | 9 => 0x002409783ab81cb0fde087c3bf887f000200e808b027b01c00404120847b
  | 10 => 0x13fc0454044813703d824b011c08af012e03c4128813900f800903e203c9
  | 11 => 0x01d8047079000e9010021701c58429001e004003a0134079809900e4889e
  | 12 => 0x010c13881138e08090c02343f1900d008c02500220070038c093c0968468
  | 13 => 0x003e115c247a56f00064bdc131888d009c07a808600fe088c04481e09014
  | 14 => 0x02060fb04fc0079072020162f01ed100fc01c422803b0222e03907620ed4
  | _ => 0x0fd803bc7bd928b012a46563baf36f020800101060854024807907a0821e

def program (g h : Fin 16) := (table h >>> (15*g.val))%2^15

def seed (g h : Fin 16) (a b : Bool) :=
  0xd ||| (a.toNat <<< 1) ||| (b.toNat <<< 4) ||| (program g h <<< 5)

abbrev Good (x : Nat) (a p q : Bool) :=
  Safe x ∧ enable (resume x)=a ∧ verify p q (resume x) 15=true

abbrev Checked (h : Fin 16) :=
  ∀ g : Fin 16, ∀ a b : Bool,
    Good (seed g h a b) a (Program.value g a b) (Program.value h a b)

set_option maxRecDepth 12000
set_option maxHeartbeats 14000000

private theorem v0 : Checked 0 := by decide +kernel
private theorem v1 : Checked 1 := by decide +kernel
private theorem v2 : Checked 2 := by decide +kernel
private theorem v3 : Checked 3 := by decide +kernel
private theorem v4 : Checked 4 := by decide +kernel
private theorem v5 : Checked 5 := by decide +kernel
private theorem v6 : Checked 6 := by decide +kernel
private theorem v7 : Checked 7 := by decide +kernel
private theorem v8 : Checked 8 := by decide +kernel
private theorem v9 : Checked 9 := by decide +kernel
private theorem v10 : Checked 10 := by decide +kernel
private theorem v11 : Checked 11 := by decide +kernel
private theorem v12 : Checked 12 := by decide +kernel
private theorem v13 : Checked 13 := by decide +kernel
private theorem v14 : Checked 14 := by decide +kernel
private theorem v15 : Checked 15 := by decide +kernel

theorem checked (h : Fin 16) : Checked h := by
  obtain ⟨i,l⟩ := h
  match i with
  | 0 => exact v0
  | 1 => exact v1
  | 2 => exact v2
  | 3 => exact v3
  | 4 => exact v4
  | 5 => exact v5
  | 6 => exact v6
  | 7 => exact v7
  | 8 => exact v8
  | 9 => exact v9
  | 10 => exact v10
  | 11 => exact v11
  | 12 => exact v12
  | 13 => exact v13
  | 14 => exact v14
  | 15 => exact v15
  | _+16 => omega

end Rule30.Quick.Dispatch
