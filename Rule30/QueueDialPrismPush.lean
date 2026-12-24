import Rule30.QueueDialPrismWriter

/-! Track the record range across an arbitrary string of appends.
Empty initial queues and exactly aligned nonempty queues are allowed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
open Pulse (Word)
open Tint (power)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

theorem renewed (s r : Nat) (empty b : Bool) (h : ready p w s r empty) :
    ready p w (s+r*(4+2*b.toNat)) (r*8) false := by
  rw [ready,if_neg Bool.false_ne_true]
  cases empty
  · obtain ⟨a,k,g⟩ := h
    have y := another p w _ (another p w _ (another p w _ g))
    rw [show r*2*2*2=r*8 by omega] at y
    exact ⟨by cases b <;> simp <;> omega,by cases b <;> simp <;> omega,y⟩
  obtain ⟨a,g⟩ := h
  have y := another p w _ (another p w _ g)
  rw [show s*2*2=r*8 by omega] at y
  have d : 0<s := by obtain ⟨i,rfl⟩ := g;exact Tint.positive ..
  exact ⟨by cases b <;> simp <;> omega,by cases b <;> simp <;> omega,y⟩

theorem pushed (s r : Nat) (empty : Bool) (v : Word) (h : ready p w s r empty) (t : Nat) :
    push (Tint.output p w) s empty v t ↔ t=s+r*body v := by
  induction v generalizing s r empty with
  | nil => simp [push,body]
  | cons b v ih =>
    rw [push,body,Nat.mul_add r,←Nat.add_assoc,←Nat.mul_assoc r 8 (body v)]
    have y := ih _ _ _ (renewed p w s r empty b h)
    constructor
    · rintro ⟨u,a,f⟩
      rw [(written _ _ _ _ _ _ h _).mp a] at f
      exact y.mp f
    exact fun e => ⟨_,(written _ _ _ _ _ _ h _).mpr rfl,y.mpr e⟩

theorem start : ready p w (Wake.seedTime p w) (Gauge.scale p w) true :=
  ⟨rfl,0,Tint.base ..⟩

theorem loaded (t : Nat) :
    push (Tint.output p w) (Wake.seedTime p w) true w t ↔ t=Gauge.age p w 0 := by
  rw [pushed _ _ _ _ _ _ (start ..),Wake.seedTime,Gauge.age,Gong.release,Nat.mul_add,
    Nat.add_comm,show HiddenTile.Ivy.Fifo.line p w 0=w from rfl]
  rw [Gauge.rank,Nat.mul_zero,Nat.add_zero,Nat.mul_comm 2,Gauge.scale]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
