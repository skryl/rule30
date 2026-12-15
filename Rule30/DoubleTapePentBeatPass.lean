import Rule30.DoubleTapePentBeatWords

/-! Window recognition at a fixed physical site. A window beginning
near a handoff may straddle it, so the next ten samples are included. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
open Routing.Op
set_option Elab.async false

def trace (x : Row) (t : Nat) := run x t (-535)
def hears (second : Bool) (x : Row) (t : Nat) := reads second (trace x) t
def alarm (x : Row) (t : Nat) := hears false x t
def Continues (y : Row) (next : Bool) : Prop :=
  if next then ∃ e b z,LeftEq y ((loop e b).make z) else y=Flash.tail

variable {x y : Row} {e b r next : Bool} {s : State} {t : Nat}

theorem Continues.follows (c : Continues y next) : Follows y next := by
  cases next
  · exact c
  obtain ⟨e,b,z,h⟩ := c
  exact ⟨loop e b,z,h⟩

theorem view (a : Down x ((loop e b).make y)) (m : Mode x s)
    (c : Continues y next) (l : t<period e+10) :
    trace x t=clock e b ((loop e b).next s) next t := by
  rw [trace,clock]
  by_cases p : t<period e
  · rw [if_neg (by omega),full a m c.follows p]
  obtain ⟨d,w⟩ := (Loop.send (p:=loop e b) a m).2
  rw [(lengths e b).2.1] at d w
  rw [show run x t=run (run x (period e)) (t-period e) by
    rw [←run_add,Nat.add_sub_of_le (by omega)]]
  have z := times e
  cases next
  · change y=Flash.tail at c
    subst y
    rw [if_neg (by simp),terminal (s:=(loop e b).next s) ⟨d,w⟩ e,
      Nat.add_sub_of_le (by omega),strip,if_neg (by omega),if_neg (by simp),quiet _ _ _ (by omega)]
  obtain ⟨e',b',z',h⟩ := c
  have g := times e'
  rw [if_pos ⟨rfl,by omega⟩,early (e:=e') (b:=b') (y:=z') (LeftEq.trans d h) (by omega)]
  exact initial e' b' ⟨t-period e,by omega⟩

theorem hear (a : Down x ((loop e b).make y)) (m : Mode x s)
    (c : Continues y next) (r : Bool) (l : t<period e) :
    hears r x t ↔ e=true ∧ (loop e b).next s=0 ∧ t=1250+r.toNat := by
  rw [←detect e b ((loop e b).next s) next r l]
  apply forall_congr'
  intro i
  rw [view a m c (by omega)]

theorem no_end (m : Flash.End x s) (r : Bool) (t : Nat) : ¬hears r x t := by
  intro h
  apply no_stock false r (period false+t-delay false)
  intro i
  rw [←h i,trace,terminal m false]
  have z := times false
  rw [show period false+(t+i.val)-delay false=period false+t-delay false+i.val by omega]

theorem hears_add (r : Bool) (x : Row) (u t : Nat) :
    hears r (run x u) t ↔ hears r x (u+t) := by
  simp only [hears,reads,trace,←run_add,Nat.add_assoc]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
