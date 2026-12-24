import Rule30.CouplerStripeSwitchPins

/-! The actual first updates compute two independent ORs. One
controls whether the second register remains a guarded site. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def launch (m : Input) := if m.near then 119 else 8
def supply (m : Input) := if m.near then 34 else 66

variable {m : Input} {x : Row}

theorem initial (h : m.Ready x) :
    ray x 1 0=m.near ∧ ray x 1 16=(m.a || m.b) := by
  have b := m.bounds
  have pair (i : Int) (l : i≤16) :
      ray x 1 i=localRule (m.initial (i-2)) (m.initial (i-1)) (m.initial i) := by
    rw [Carrier.advance]
    simp only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero]
    rw [h _ (by omega),h _ (by omega),h _ (by omega)]
  rw [pair _ (by decide),pair _ (by decide),
    show (0:Int)-2= -2 by decide,show (0:Int)-1= -1 by decide,
    show (16:Int)-2=14 by decide,show (16:Int)-1=15 by decide]
  simp [Input.initial,localRule,show background (-2)=false by decide,
    show background 14=false by decide,Input.near]

theorem anchor (h : m.Ready x) :
    Wave x (-3) 0 12 ∧ Wave x (-2) 0 12 := by
  have a := west (m.steady h) (-3) (by decide)
  have b := west (m.steady h) (-2) (by decide)
  rw [show template (-3)=12 by decide] at a
  rw [show template (-2)=12 by decide] at b
  exact ⟨a,b⟩

theorem third (h : m.Ready x) :
    ray x 3 (-1)=false ∧ ray x 3 0=(!m.near) := by
  obtain ⟨a,b⟩ := anchor h
  have p (t : Nat) : ray x (t+1) (-1)=localRule (bit 12 t) (bit 12 t) (ray x t (-1)) := by
    rw [Carrier.advance,show (-1:Int)-2= -3 by decide,show (-1:Int)-1= -2 by decide,
      a _ (Nat.zero_le _),b _ (Nat.zero_le _)]
  have r (t : Nat) :
      ray x (t+1) 0=localRule (bit 12 t) (ray x t (-1)) (ray x t 0) := by
    rw [Carrier.advance,show (0:Int)-2= -2 by decide,show (0:Int)-1= -1 by decide,
      b _ (Nat.zero_le _)]
  have z : ray x 0 (-1)=m.u := by
    simpa [ray,Rule30.run,Input.initial] using h (-1) (by omega)
  rw [p 2,r 2,r 1,p 1,p 0,z,(initial h).1]
  unfold Input.near
  cases m.u <;> cases m.v <;> decide

theorem launchRule (m : Input) :
    Rule 12 0 (launch m) ∧ launch m<128 ∧ bit (launch m) 3=(!m.near) := by
  unfold launch
  cases m.near <;> decide

theorem armed (h : m.Ready x) : Station x 0 3 (launch m) := by
  obtain ⟨a,b⟩ := anchor h
  have z := third h
  have v : Wave x (-1) 3 0 :=
    renew (a:=12) (b:=12) (a.wait (by decide)) (b.wait (by decide))
      (by decide) (by decide) (by rw [zero,z.1])
  have p := launchRule m
  exact ⟨v,renew (b.wait (by decide)) v p.1 p.2.1 (z.2.trans p.2.2.symm)⟩

theorem first (h : m.Ready x) : First x 0 (↑m.gate) 350 (supply m) := by
  have a := armed h
  unfold launch at a
  unfold Input.gate supply
  cases e : m.near <;> simp only [e,Bool.false_eq_true,↓reduceIte] at a ⊢
  · exact (valid8.first a).wait (by decide)
  exact (valid119.first a).wait (by decide)

end Rule30.WriteChain.Switch
