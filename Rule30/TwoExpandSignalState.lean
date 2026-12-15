import Rule30.TwoExpandSignalKey

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Key
variable {m : Nat}

abbrev Program (m : Nat) := Fin m → Instr (Fin m)
abbrev State (m : Nat) := Config (Fin m)

def date (c : State m) (k : Nat) :=
  scale*pack c.pc (magnitude c k)

def code (p : Program m) (c : State m) (k : Nat) :=
  stream c.pc (magnitude c k) (p c.pc)

theorem encoded (p : Program m) (c : State m) (k : Nat) :
    177*179*slot c.pc (magnitude c k) (p c.pc)=
      date (Two.step p c) (k+spent p c) := by
  obtain ⟨q,x,y⟩ := c
  cases e : p q with
  | halt =>
    simp [slot,short,date,Two.step,spent,e,lastSlot,magnitude,pack,scale]
    omega
  | incX u | incY u =>
    simp [slot,short,date,Two.step,spent,e,lastSlot,magnitude,pack,scale,xmore,ymore]
    rw [Nat.mul_left_comm (radix _)]
    omega
  | decX u v =>
    cases x with
    | zero =>
      simp [slot,short,date,Two.step,spent,e,lastSlot,magnitude,pack,scale,even,extra]
      rw [Nat.mul_left_comm (radix _)]
      omega
    | succ x =>
      simp [slot,short,date,Two.step,spent,e,firstSlot,magnitude,pack,scale,even,xmore,extra]
      rw [Nat.mul_left_comm (radix _),Nat.mul_left_comm (radix _)]
      omega
  | decY u v =>
    cases y with
    | zero =>
      simp [slot,short,date,Two.step,spent,e,lastSlot,magnitude,pack,scale,triple,extra]
      rw [Nat.mul_left_comm (radix _)]
      omega
    | succ y =>
      simp [slot,short,date,Two.step,spent,e,firstSlot,magnitude,pack,scale,triple,ymore,extra]
      rw [Nat.mul_left_comm (radix _),Nat.mul_left_comm (radix _)]
      omega

theorem pc (q : Fin m) (n : Nat) : pack q n%radix m=q.val := by
  rw [pack,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by unfold radix;omega)]

theorem operand (q : Fin m) (n : Nat) : pack q n/radix m=n := by
  rw [pack,Nat.add_comm,Nat.add_mul_div_left _ _ (by unfold radix;omega),
    Nat.div_eq_of_lt (by unfold radix;omega),Nat.zero_add]

theorem read (c : State m) (k : Nat) :
    date c k/scale%radix m=c.pc.val ∧ date c k/scale/radix m=number c.x c.y k := by
  rw [date,Nat.mul_div_cancel_left _ (by decide : 0<scale),pc,operand]
  exact ⟨rfl,rfl⟩

theorem inject {c d : State m} {i j : Nat} (e : date c i=date d j) : c=d ∧ i=j := by
  have h := read c i
  rw [e,(read d j).1,(read d j).2] at h
  obtain ⟨a,b,g⟩ := Expand.injective h.2
  have f := Fin.ext h.1
  cases c; cases d; simp_all

end Key

end Rule30.Two.Expand.Signal
