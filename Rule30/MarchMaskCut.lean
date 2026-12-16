import Rule30.MarchMaskFinite

namespace Rule30.MovingReel.March.Mask
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d v : Bool} {n i : Nat}
open Toggle (pad model sense result head cmd cargo payload orders sameHead strip operating)

open Log (Split front)

theorem face (e : a≠b) :
    ∀t : Fin 18, ((select a).left.testBit t.val=(select b).left.testBit t.val ↔ t.val<17) ∧
      (t.val<17 → (select a).low.testBit t.val=(select b).low.testBit t.val) := by
  cases a <;> cases b <;> first | contradiction | decide +kernel

theorem columns (e : a≠b) (p q : Row) {t : Nat} (l : i+t≤17) :
    (Echo.cell (select a) p i t=Echo.cell (select b) q i t ↔ i+t<17) ∧
    (t<17 → (Echo.pair (select a) p i).2.testBit t=(Echo.pair (select b) q i).2.testBit t) := by
  induction i generalizing t with
  | zero =>
    rw [Echo.cell,Echo.cell,if_pos (by omega),if_pos (by omega),Nat.zero_add]
    exact face e ⟨t,by omega⟩
  | succ i ih =>
    have u := ih (t:=t) (by omega)
    have r := ih (t:=t+1) (by omega)
    have z := u.1.mpr (by omega)
    constructor
    · rw [Echo.past _ _ _ (by omega),Echo.past _ _ _ (by omega),z,u.2 (by omega)]
      rw [show i+1+t=i+(t+1) by omega,←r.1]
      exact (by decide : ∀x y z : Bool,((x ^^ y)=(x ^^ z) ↔ y=z)) _ _ _
    intro _
    rw [Echo.back,Echo.back]
    rw [Echo.cell,Echo.cell,if_pos (by omega),if_pos (by omega)] at z
    exact z

theorem polarity (e : a≠b) (p q : Row) :
    Split (Echo.field (select a) p) (Echo.field (select b) q) 30 := by
  constructor
  · intro r l _
    by_cases h : r< -13
    · rw [front _ _ h,front _ _ h]
      exact (columns e p q (by omega)).1.mpr (by omega)
    rw [Echo.field,Echo.field,if_pos (by omega),if_pos (by omega)]
    cases a <;> cases b <;> rfl
  intro u
  rw [front _ _ (by omega),front _ _ (by omega)] at u
  exact (by decide : ¬17+0<17) ((columns e p q (i:=17) (t:=0) (by decide)).1.mp u)

theorem first (e : a≠b) (p q : Row) (f : Fifo.Gate) :
    Split (install f a p) (install f b q) 896 := by
  have s := ((polarity e (load a p) (load b q)).cons keep).cons keep
  have t := s.many (Duo.gate fun x _=>x)
  exact (((t.many Duo.take).duo.many Duo.put).many (Duo.gate f))

end Rule30.MovingReel.March.Mask
