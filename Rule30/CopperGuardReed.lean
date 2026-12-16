import Rule30.PentaChorusDates
import Rule30.CompassQueueFlarePortReady
/-! A repeatable four-cell test. At a resting 0001 a following
0001 sends the return wave. All other four-bit words restore the
entire western half including the same 0001, eleven ticks later.
No assumption is made on any higher cell. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000


def Rest (x : Row) (b : Int) := Base x b 119 ∧ word x b 4=8
def input (x : Row) (b : Int) := word x (b+4) 4
def fires (x : Row) (b : Int) := input x b=8

def mask : Bool → Nat → Nat
  | false, 0 => 0x100010001000100010001000100000001000100010001000100010001000100
  | false, 1 => 0x2000200000002000000020002000200020002000000020000000200020002000
  | false, 2 => 0x10001000100000000000100010001000100010000000000000001000100010
  | false, 3 => 0x8080000000008000808000000080800080000000008000008080000000808000
  | false, 4 => 0x2000000020002000200000002000200020000000200020002000000020002
  | false, 5 => 0x400000404000004040000000400000400000004040000000400000004000004
  | false, 6 => 0x40000000440004004000000044000000040000004000040040000000440
  | false, 7 => 0x400040004040400040004000404040004000400000400000400040004000400
  | false, 8 => 0x4000040044000400000004000400040004000400400004000000040004000400
  | false, 9 => 0x400040004000004000004000400040004000400000004040000040004000404
  | false, 10 => 0x800088008000000000008000800088008000880000008000000080008000880
  | false, 11 => 0x100010001000100010001000100010001000100000001000100010001000100
  | true, 0 => 0x10000000000000000000000000000000000
  | true, 1 => 0x20000000000000000000000000000000000000000000000000000000
  | true, 2 => 0x100000000000000000
  | true, 3 => 0x800000000000000000000000000000008000000000000000000000000000
  | true, 4 => 0x20000000000000000000000000000000200000000
  | true, 5 => 0x4000000000000000400000000000000040000000000000000000000000000
  | true, 6 => 0x4000000000000000000000000000000040000000
  | true, 7 => 0x400000000000000040000000000000000000000000000000400000000
  | true, 8 => 0x40000000000000004000000000000000400000000000000040000000000000
  | true, 9 => 0x40000000000000004000000000000000400000000000000040000
  | true, 10 => 0x8000000080000000800000000000000000000000800000008000000000000000
  | true, 11 => 0x1000000000000000100000000000000010000000000000001
  | _, _ => 0

private theorem table : ∀a : Bool,∀t : Fin 11,
    Fixed 8 (119+39*↑t.val) (mask a t.val) (mask a (t.val+1)) := by
  decide +kernel

variable {x : Row} {b : Int} {a : Bool} {t : Nat}

theorem packed (x : Row) (b : Int) : word x b 8=word x b 4+16*input x b := by
  unfold input
  rw [show b+4=b+1+1+1+1 by omega]
  simp only [word]
  omega

theorem initial (g : Rest x b) (e : fires x b ↔ a=true) :
    Band x b 119 8 (mask a 0) := by
  have y : ∀z : Bool,∀v : Fin 16,(v.val=8 ↔ z=true) →
      (mask z 0).testBit (8+16*v.val)=true := by decide +kernel
  refine ⟨g.1,?_⟩
  rw [packed,g.2]
  exact y a ⟨_,short x (b+4) 4⟩ e

theorem transit (g : Rest x b) (e : fires x b ↔ a=true) (u : t≤11) :
    Band (run x t) b (119+39*↑t) 8 (mask a t) := by
  induction t with
  | zero => exact initial g e
  | succ t ih =>
    have v := (ih (by omega)).next (fixed (by decide) (table a ⟨t,by omega⟩))
    dsimp only at v
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
        show 119+39*↑t+39=(119:Int)+39*↑(t+1:Nat) by omega] at v
    exact v

theorem decision (g : Rest x b) (e : fires x b ↔ a=true) :
    Base (run x 11) b 119 ∧ word (run x 11) b 4=(if a then 0 else 8) := by
  have q := transit g e (t:=11) (by decide)
  have f : ∀z : Bool,∀v : Fin 256,(mask z 11).testBit v.val=true →
      v.val%16=if z then 0 else 8 := by decide +kernel
  refine ⟨q.1.phase (by decide),?_⟩
  have v := f a ⟨_,short (run x 11) b 8⟩ q.2
  rwa [show word (run x 11) b 8%16=word (run x 11) b 4 from
    Port.shrink _ _ 8 4 (by decide)] at v

theorem reset (g : Rest x b) (e : ¬fires x b) : Rest (run x 11) b :=
  decision (a:=false) g (by simp [e])

theorem launch {n : Nat} (g : Rest x (3+13*↑n)) (e : fires x (3+13*↑n)) :
    Wave (run x 11) (site n) 13 := by
  have q := decision (a:=true) g (by simp [e])
  have c : ∀i : Fin 32,i.val%16=0 → (flight 13).testBit i.val=true := by decide +kernel
  rw [Wave,show center (site n) 13=3+13*↑n by unfold center site;omega]
  refine ⟨q.1.phase (by decide),?_⟩
  apply c ⟨_,short _ _ 5⟩
  exact (crop _ _ 4).trans q.2

end Rule30.Copper.GuardReed
