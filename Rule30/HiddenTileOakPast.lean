import Rule30.HiddenTileOakField

/-! Any predecessor of the western stock contains a longer
initial strip of that stock, up to a linear loss at its edge.
Six cuts consume 41 cells over six physical ticks. -/
namespace Rule30.HiddenTile.Oak
open Rotor.Front.Pair.Compass (bit)

private def back (u v : Bool) (p : Int) : Nat → Bool × Bool
  | 0 => (u,v)
  | j+1 =>
    let s := back u v p j
    (bit (p-1-↑j) ^^ (s.1 || s.2),s.1)

private def Cut (q : Int) (h : Nat) :=
  (q%101=88 ∧ h=1) ∨ (q%101=74 ∧ h=4) ∨ (q%101=55 ∧ h=2) ∨
  (q%101=39 ∧ h=3) ∨ (q%101=19 ∧ h=0) ∨ (q%101=2 ∧ h=0)

variable {x : Row} {a p : Int} {d h t : Nat}

private theorem path (g : Base (step x) a p) (j : Nat) {u : Int}
    (e : (p+a)%101=u%101) :
    back (x (a-1)) (x a) u j=(x (a-1-↑j),x (a-↑j)) := by
  induction j with
  | zero => simp [back]
  | succ j ih =>
    rw [back,ih]
    have q := g (a-1-↑j) (by omega)
    rw [step,localRule,show a-1-↑j+1=a-↑j by omega,bit.same (j:=u-1-↑j) (by omega)] at q
    rw [show a-1-↑(j+1:Nat)=a-1-↑j-1 by omega,
      show a-↑(j+1:Nat)=a-1-↑j by omega,←q]
    simp [Bool.xor_assoc]

private theorem track (g : Base (step x) a p) (e : x (a-1-↑d)=true)
    (w : bit (p+a-11-↑d)=true) : Base x (a-↑d) (p-10) := by
  let y : Row := fun i => bit (p-10+i)
  let j := a-1-↑d
  have z : x j=true := e
  have f : y j=true := by unfold y j;rw [show p-10+(a-1-↑d)=p+a-11-↑d by omega,w]
  have same (i : Int) (l : i≤j) : step x i=step y i := by
    rw [g _ (by unfold j at l;omega),step,localRule]
    dsimp only [y]
    have v := Rotor.Front.Pair.Compass.stock.next 0 (p-10+i-1-95)
    simp only [Rotor.Front.Pair.Compass.stock] at v
    rw [bit.same (j:=p+i) (by omega),bit.same (i:=95+(p-10+i-1-95)+11*↑(0:Nat))
      (j:=p-10+(i-1)) (by omega),bit.same (i:=95+(p-10+i-1-95+1)+11*↑(0:Nat))
      (j:=p-10+i) (by omega),bit.same (i:=95+(p-10+i-1-95+2)+11*↑(0:Nat))
      (j:=p-10+(i+1)) (by omega)] at v
    exact v
  have pair (k : Nat) : x (j-↑k)=y (j-↑k) ∧ x (j-↑k-1)=y (j-↑k-1) := by
    induction k with
    | zero =>
      have q := same j (by omega)
      simp only [step,localRule,z,f,Bool.true_or] at q
      simp only [Int.natCast_zero,Int.sub_zero,z,f,true_and]
      exact (show ∀ b c : Bool, (b ^^ true)=(c ^^ true) → b=c by decide) _ _ q
    | succ k ih =>
      rw [show j-↑(k+1:Nat)=j-↑k-1 by omega]
      refine ⟨ih.2,?_⟩
      have q := same (j-↑k-1) (by omega)
      rw [step,step,ih.2,show j-↑k-1+1=j-↑k by omega,ih.1] at q
      exact (show ∀ b c u v : Bool, localRule b u v=localRule c u v → b=c by decide) _ _ _ _ q
  intro i hi
  have q := (pair (j-i).toNat).1
  rwa [show j-↑(j-i).toNat=i by unfold j;omega] at q


private theorem drop (g : Base (step x) a p) {u : Int} {n : Nat} (w : (p+a)%101=u%101)
    (b : ∀ l r,(back l r u d).1=true) (z : bit (u-11-↑d)=true)
    (e : Cut (p-10+(a-↑d)) n) (l : d+n≤7+h) :
    ∃d n : Nat,Base x (a-↑d) (p-10) ∧ Cut (p-10+(a-↑d)) n ∧ d+n≤7+h := by
  have r := b (x (a-1)) (x a)
  rw [path g d w] at r
  exact ⟨d,n,track g r ((bit.same (by omega)).trans z),e,l⟩

private theorem prior (g : Base (step x) a p) (c : Cut (p+a) h) :
    ∃d n : Nat,Base x (a-↑d) (p-10) ∧ Cut (p-10+(a-↑d)) n ∧ d+n≤7+h := by
  rcases c with q|q|q|q|q|q
  · exact drop g (u:=88) (d:=4) (n:=4) (by omega) (by decide +kernel) (by decide)
      (by unfold Cut;omega) (by omega)
  · exact drop g (u:=74) (d:=9) (n:=2) (by omega) (by decide +kernel) (by decide)
      (by unfold Cut;omega) (by omega)
  · exact drop g (u:=55) (d:=6) (n:=3) (by omega) (by decide +kernel) (by decide)
      (by unfold Cut;omega) (by omega)
  · exact drop g (u:=39) (d:=10) (n:=0) (by omega) (by decide +kernel) (by decide)
      (by unfold Cut;omega) (by omega)
  · exact drop g (u:=19) (d:=7) (n:=0) (by omega) (by decide +kernel) (by decide)
      (by unfold Cut;omega) (by omega)
  · exact drop g (u:=2) (d:=5) (n:=1) (by omega) (by decide +kernel) (by decide)
      (by unfold Cut;omega) (by omega)

private theorem past (g : Base (run x t) a p) (c : Cut (p+a) h) :
    Base x (a-7*↑t-↑h) (p-10*↑t) := by
  induction t generalizing a p h with
  | zero =>
    intro i hi
    rw [show p-10*↑(0:Nat)=p by omega]
    exact g _ (by omega)
  | succ t ih =>
    obtain ⟨d,n,e,l,u⟩ := prior g c
    intro i hi
    rw [show p-10*↑(t+1:Nat)=p-10-10*↑t by omega]
    exact ih e l _ (by omega)

theorem background (g : Base (run x t) (-8799) 100) :
    Base x (-8800-7*↑t) (100-10*↑t) := by
  rw [show (-8800:Int)-7*↑t= -8799-7*↑t-↑(1:Nat) by omega]
  exact past g (by unfold Cut;decide)

end Rule30.HiddenTile.Oak
