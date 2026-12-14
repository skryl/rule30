import Rule30.WatchHeadRenewSignal

/-!
At tick seven the address can be changed at one literal site.
Two ticks later every site strictly below the launch agrees with
the natural run. Both the upper infinite continuation and the
lower decision now use the substituted address.
-/
namespace Rule30.HeadRenew.Input

open HeadSplit (put)
open Packet (Has evolve)

variable (c : Input)

def slot (p : Bool) := 0x3e1+8*p.toNat
def setting (p : Bool) := put (run c.seed 7) (c.source+1) p

theorem seven (i : Nat) :
    (slot c.q).testBit i=run c.seed 7 (c.source-2+↑i) := by
  have a : ∀ q : Bool, evolve (word true false q) 7=slot q := by decide +kernel
  have h : Has c.seed (c.source-9) (i+1+2*7) (word true false c.q) := fun j _ => c.port j
  rw [←a,show c.source-2=c.source-9+↑(7:Nat) by omega]
  exact h.after 7 (m:=i+1) (Nat.le_refl _) i (by omega)

theorem control_bit : run c.seed 7 (c.source+1)=c.q := by
  have u : ∀ q : Bool, (slot q).testBit 3=q := by decide +kernel
  simpa [u,show c.source-2+3=c.source+1 by omega] using (c.seven 3).symm

theorem changed (p : Bool) (i : Nat) :
    (slot p).testBit i=c.setting p (c.source-2+↑i) := by
  have b : ∀ p q : Bool, ∀ i : Fin 10, (slot p).testBit i.val =
      if i.val=3 then p else (slot q).testBit i.val := by decide +kernel
  rw [setting,put,←c.seven]
  simp only [show c.source-2+↑i=c.source+1 ↔ i=3 by omega]
  by_cases a : i<10
  · exact b p c.q ⟨i,a⟩
  have z : ∀ p : Bool, slot p<2^10 := by decide +kernel
  have l (q : Bool) : (slot q).testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (z q)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [l,l,if_neg (by omega)]

theorem selected (p : Bool) :
    Port (step (c.setting p)) (c.source-1) p p (!p) := by
  have a : ∀ q : Bool, evolve (slot q) 1=word q q (!q) := by decide +kernel
  intro i
  have h : Has (c.setting p) (c.source-2) (i+1+2*1) (slot p) := fun j _ => c.changed p j
  rw [←a,show c.source-1=c.source-2+↑(1:Nat) by omega]
  exact h.after 1 (m:=i+1) (Nat.le_refl _) i (by omega)

private theorem below (p : Bool) (i : Int) (hi : i<c.source) :
    step (c.setting p) i=run c.seed 8 i := by
  by_cases e : i=c.source-1
  · rw [e,(c.selected p).read.1.2.2,c.stored.read.1.2.2]
  change step (c.setting p) i=step (run c.seed 7) i
  rw [step,step,setting,put,put,put,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem shield (p : Bool) (i : Int) (hi : i<c.source) :
    step (step (c.setting p)) i=run c.seed 9 i := by
  change _=step (run c.seed 8) i
  conv => rhs;rw [step]
  rw [step,c.below p (i-1) (by omega),c.below p i hi]
  by_cases e : i=c.source-1
  · simp [e,c.stored.read.1.2.2,localRule]
  rw [c.below p (i+1) (by omega)]

theorem switch (p : Bool) :
    Holds (step (c.setting p)) (c.counts p).next ∧
    c.Ready (step (c.setting p)) p p (!p) := by
  have a := c.space
  refine ⟨⟨?_,?_⟩,c.selected p,c.armed.not_changed (c.shield p)⟩
  · rw [(move _).1,(c.positions p).1]
    have e := c.initial.step.edge
    rw [(move _).1,(c.positions _).1] at e
    constructor
    · rw [c.below _ _ (by omega),e.1]
    intro i hi
    rw [c.below _ _ (by omega),e.2 i hi]
  rw [(move _).2.1,(c.positions _).2.2,show c.source-9+8=c.source-1 by omega,
    (c.parity _).2.2.1,(c.parity _).2.2.2]
  exact c.selected p

end Rule30.HeadRenew.Input
