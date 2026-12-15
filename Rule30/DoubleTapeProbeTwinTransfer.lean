import Rule30.DoubleTapeProbeTwin

/-! The western magnitude has literal low binary digits on rays
−16 and −17. Its low write at tick 22 is conditioned by the real
eastern zero bit. Two three-tap gates yield one full increment. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
open Ruler
set_option Elab.async false

def bit0 (a : Nat) := decide (a%2=1)
def bit1 (a : Nat) := decide (a/2%2=1)
def panelValue (x : Row) := (x (-16)).toNat+2*(x (-17)).toNat
def Register (x : Row) (a n : Nat) := Seven.Ready x (6*a) (48*n)

structure Output (x : Row) (n : Nat) : Prop where
  sample : frame x 11 0=decide (n=0)
  pulse : frame x 20 (-12)= !frame x 11 0
  low : frame x 22 (-16)=(x (-16) ^^ frame x 20 (-12))
  top : frame x 21 (-17)=(x (-17) ^^ (!x (-16) && frame x 20 (-12)))

structure Kept (x : Row) : Prop where
  first : frame x 1551360 (-16)=frame x 22 (-16) ∧
    frame x 1551360 (-17)=frame x 21 (-17)
  second : frame x 3102720 (-16)=frame x 1551382 (-16) ∧
    frame x 3102720 (-17)=frame x 1551381 (-17)
  low : frame x 3102720 (-16)=frame x 22 (-16)
  high : frame x 3102720 (-17)= !frame x 21 (-17)
  carry : frame x 3102720 (-17)=(x (-17) ^^ x (-16))

variable {x : Row} {a n i : Nat}

private theorem digits (a : Nat) :
    Seven.low (6*a)=false ∧ Seven.mid (6*a)=bit0 a ∧ Seven.top (6*a)=bit1 a := by
  have t : ∀ j : Fin 4,
      Seven.low (6*j.val)=false ∧ Seven.mid (6*j.val)=bit0 j.val ∧
      Seven.top (6*j.val)=bit1 j.val := by decide +kernel
  have r := t ⟨a%4,by omega⟩
  dsimp only at r
  rw [←Seven.low.cycle,←Seven.mid.cycle,←Seven.top.cycle,
    show 6*(a%4)%8=6*a%8 by omega,Seven.low.cycle,Seven.mid.cycle,Seven.top.cycle,
    show bit0 (a%4)=bit0 a by unfold bit0;apply decide_eq_decide.mpr;omega,
    show bit1 (a%4)=bit1 a by unfold bit1;apply decide_eq_decide.mpr;omega] at r
  exact r

theorem Register.bits (h : Register x a n) :
    x (-12)=false ∧ x (-16)=bit0 a ∧ x (-17)=bit1 a := by
  obtain ⟨f,b,c⟩ := digits a
  obtain ⟨u,v,w⟩ := Seven.Ready.raw h
  exact ⟨u.trans f,v.trans b,w.trans c⟩

theorem Register.read (h : Register x a n) : panelValue x=a%4 := by
  rw [panelValue,h.bits.2.1,h.bits.2.2]
  unfold bit0 bit1
  by_cases e : a%2=1 <;> by_cases f : a/2%2=1 <;> simp [e,f] <;> omega

theorem Register.output (h : Register x a n) : Output x n := by
  have g := Seven.Ready.signal h
  have q := (show Seven.Ready x (6*a) (48*n) from h).1.probe.2
  have l : frame x 11 0=decide (n=0) := by
    simpa only [Probe.sample,Bool.false_xor,show 48*n=0 ↔ n=0 by omega] using q
  obtain ⟨r,s,t⟩ := Seven.Ready.raw h
  rw [(digits a).1] at r
  have lo := g.low
  have hi := g.top
  simp only [(digits a).1,show 48*n=0 ↔ n=0 by omega] at lo hi
  refine ⟨l,?_,?_,?_⟩
  · rw [lo,l,Seven.first,Bool.false_xor]
  · rw [s,g.mid]
  rw [hi,s,t,lo]
  cases Seven.mid (6*a) <;> cases Seven.top (6*a) <;> cases decide (n=0) <;> decide

theorem Register.stop (h : Register x a 0) :
    frame x 20 (-12)=x (-12) ∧ frame x 22 (-16)=x (-16) ∧
    frame x 21 (-17)=x (-17) := by
  have v := h.output
  rw [v.low,v.top,v.pulse,v.sample,h.bits.1]
  simp

theorem Register.advance (h : Register x a n) (le : i≤n) :
    Register (frame x (ticks i)) (a+i) (n-i) := by
  have q := Seven.Ready.advance h (i:=6*i) (by omega)
  rwa [show 6*a+6*i=6*(a+i) by omega,show 48*n-8*(6*i)=48*(n-i) by omega,
    show duration (8*(6*i))=ticks i by unfold ticks duration;omega] at q

theorem Register.step (h : Register x a (n+1)) :
    Register (frame x 3102720) (a+1) n := h.advance (i:=1) (by omega)

theorem Register.kept (h : Register x a (n+1)) : Kept x := by
  have r := h.output
  have roll : Seven.Ready x (6*a) (48*n+24+24) := by
    rw [show 48*n+24+24=48*(n+1) by omega]
    exact h
  obtain ⟨_,lo,hi⟩ := roll.copy
  obtain ⟨_,k,b⟩ := roll.step.copy
  rw [←Ruler.add,←Ruler.add] at k b
  have pos : frame x 20 (-12)=true := by rw [r.pulse,r.sample,decide_eq_false (by omega)];rfl
  have low : frame x 3102720 (-16)=frame x 22 (-16) := by
    rw [h.step.bits.2.1,r.low,pos,h.bits.2.1,Bool.xor_true]
    unfold bit0
    by_cases e : a%2=1
    · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
    rw [decide_eq_false e,decide_eq_true (by omega)];rfl
  have c : frame x 3102720 (-17)=(x (-17) ^^ x (-16)) := by
    rw [h.step.bits.2.2,h.bits.2.2,h.bits.2.1]
    unfold bit0 bit1
    by_cases e : a%2=1 <;> by_cases f : a/2%2=1 <;>
      simp [e,f] <;> omega
  refine ⟨⟨lo,hi⟩,⟨k,b⟩,low,?_,c⟩
  rw [c,r.top,pos]
  cases x (-17) <;> cases x (-16) <;> decide

theorem Twin.register (h : Twin x a n) : Register x a n := h.ready

theorem Twin.transfer (h : Twin x a (n+1)) :
    Output x (n+1) ∧ Kept x ∧ Twin (frame x 3102720) (a+1) n ∧
    panelValue x=a%4 ∧ panelValue (frame x 3102720)=(a+1)%4 :=
  ⟨h.register.output,h.register.kept,h.step,h.register.read,h.step.register.read⟩

theorem Twin.endAt (h : Twin x a n) :
    let y := frame x (ticks n)
    Twin y (a+n) 0 ∧ panelValue y=(a+n)%4 ∧
    frame y 20 (-12)=y (-12) ∧ frame y 22 (-16)=y (-16) ∧
    frame y 21 (-17)=y (-17) := by
  have v := h.advance (Nat.le_refl _)
  rw [Nat.sub_self] at v
  exact ⟨v,v.register.read,v.register.stop⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter
