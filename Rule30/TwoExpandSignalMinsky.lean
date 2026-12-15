import Rule30.TwoExpandSignalSource

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

variable {Q : Type}

/-- The entire magnitude, including the inert factor of five. -/
def magnitude (c : Config Q) (k : Nat) := number c.x c.y k

def increase (p : Q → Instr Q) (c : Config Q) (k : Nat) :=
  magnitude (Two.step p c) (k+spent p c)-magnitude c k

theorem exit (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    label c.pc (chosen (magnitude c k) (p c.pc)) (p c.pc)=(Two.step p c).pc := by
  obtain ⟨q,x,y⟩ := c
  cases e : p q with
  | decX u v => cases x <;> simp [label,chosen,magnitude,even,Two.step,e]
  | decY u v => cases y <;> simp [label,chosen,magnitude,triple,Two.step,e]
  | _ => simp [Two.step,e,label]

theorem arithmetic (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    delay (magnitude c k) (p c.pc)=scale*increase p c k := by
  obtain ⟨q,x,y⟩ := c
  cases e : p q with
  | halt => simp [delay,increase,spent,e,Two.step]
  | incX u =>
    simp [increase,magnitude,delay,Two.step,spent,e,xmore,scale]
    omega
  | incY u =>
    simp [increase,magnitude,delay,Two.step,spent,e,ymore,scale]
    omega
  | decX u v =>
    cases x <;> simp [increase,magnitude,delay,Two.step,spent,e,chosen,even,scale] <;>
      simp only [xmore,extra] <;> omega
  | decY u v =>
    cases y <;> simp [increase,magnitude,delay,Two.step,spent,e,chosen,triple,scale] <;>
      simp only [ymore,extra] <;> omega

def block (p : Q → Instr Q) (c : Config Q) (k : Nat) :=
  source (magnitude c k) (p c.pc)

def endTime (p : Q → Instr Q) (c : Config Q) (k : Nat) :=
  budget (magnitude c k) (p c.pc)+179

theorem span (p : Q → Instr Q) (c : Config Q) (k : Nat) :
    elapsed (block p c k)+179=endTime p c k := by
  rw [block,common _ (show 0<magnitude c k from positive _ _ _)]
  rfl

theorem first (p : Q → Instr Q) (c : Config Q) (k : Nat) (t : Nat) :
    alarm.fires (run (seed (block p c k)) t) ↔ t=scale*increase p c k := by
  rw [trace _ (prepared _),block,signal _ (show 0<magnitude c k from positive _ _ _),arithmetic]

theorem arrive (p : Q → Instr Q) (c : Config Q) (k : Nat) (r : Scripted)
    (h : Live x 0 true (preload (block p c k++(.hold::r)))) :
    Live (run x (endTime p c k)) 0 (chosen (magnitude c k) (p c.pc)) (preload r) ∧
    label c.pc (run x (endTime p c k) 1) (p c.pc)=(Two.step p c).pc ∧
    ∀ t, t<endTime p c k → (alarm.fires (run x t) ↔ t=scale*increase p c k) := by
  rw [←span]
  have e := reuse _ _ h
  have a : result (block p c k) true=chosen (magnitude c k) (p c.pc) :=
    choice _ (show 0<magnitude c k from positive _ _ _)
  rw [a] at e
  refine ⟨e,?_,?_⟩
  · rw [show run x (elapsed (block p c k)+179) 1=_ from e.read,exit]
  intro t l
  rw [carry _ _ t l h,block,signal _ (show 0<magnitude c k from positive _ _ _),arithmetic]

end Rule30.Two.Expand.Signal
