import Rule30.ForwardLoomDrumScreen
import Rule30.ForwardLoomDrumField

/-!
A falling front passes one record per 306 sites in 1,095 ticks.
At every positive distance consisting of whole records the first
loss of the stationary rhythm is eleven ticks before the tip lands.
-/
namespace Rule30.ForwardLoom.Drum
open HiddenTile Weave Weave.Block Weave.WeighZero
open Ruler (frame)

def Fall (x : Row) (j : Int) := Low x j 2 ∧ pulse x j false
variable {x : Row} {j : Int}

theorem Fall.entry (h : Fall x j) : state0.On x (j-1401) := by
  have z : Hot x j false [weigh] := ⟨⟨h.1.block,trivial⟩,h.2⟩
  exact z.enter.2

theorem Fall.under (h : Fall x j) {t : Nat} (u : t≤1095) :
    Low (frame x t) (j-1401) (29+t) :=
  h.1.down.wait (fun r hr => (certified h.entry).1 r
    (by change r<1095;omega))

theorem Fall.step (h : Fall x j) : Fall (frame x 1095) (j-1401) := by
  have z : Hot x j false [weigh] := ⟨⟨h.1.block,trivial⟩,h.2⟩
  exact ⟨(h.under (Nat.le_refl _)).adjust (by decide),z.step.2⟩

theorem Fall.travel (h : Fall x j) (k : Nat) :
    Fall (frame x (1095*k)) (j-1401*↑k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,
      Int.sub_zero,Ruler.origin] using h
  | succ k ih =>
    rw [show 1095*(k+1)=1095*k+1095 by omega,Ruler.add,
      show j-1401*↑(k+1)=j-1401*↑k-1401 by omega]
    exact ih.step

def Probe (d gap : Nat) := d=0 ∧ gap=11 ∨ d=20 ∧ gap=43

theorem Fall.safe (h : Fall x j) {t d gap : Nat} {i : Int} (a : Probe d gap)
    (u : t<1095) (v : i+↑t≤j-306+↑d) (e : t+gap<1095 ∨ i<j-1401) :
    frame x t i=stock j (2+t) i := by
  by_cases f : i<j-1401
  · rw [h.under (by omega) i f,same_stock (k:=j) (q:=2+t) (by omega) (by omega)]
  have z : Diagonal x (j-1401) (1095+d) 0 (1095-gap) := by
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (screen_all h.entry).1
    exact (screen_all h.entry).2.1
  have dd : d≤20 := by unfold Probe at a;omega
  have w := (z t (by omega) (by omega) (i-(j-1401)).toNat (by omega)).trans
    (Drum.under j (2+t) (i-(j-1401)).toNat (by omega)).symm
  rw [show j-1401+↑(i-(j-1401)).toNat=i by omega] at w
  exact w

def mark : Nat := 0x24f3db70cb03e300ea4

theorem Fall.mark (h : Fall x j) :
    Strip (frame x 1052) (j-1401) 76 Drum.mark := by
  have w := clipped (k:=132) (by decide +kernel) (screen_all h.entry).2.2.1
  have z := Drum.travel w 28
  exact z.trim (by decide) (by decide +kernel)

theorem Fall.breaks (h : Fall x j) {d gap : Nat} (a : Probe d gap) :
    frame x (1095-gap) (j-1401+↑(gap+d))≠stock j (2+(1095-gap)) (j-1401+↑(gap+d)) := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have z := Drum.under j (2+1084) 11 (by decide)
    exact fun e => (screen_all h.entry).2.2.2 (e.trans z)
  have z := Drum.under j (2+1052) 63 (by decide)
  have w := h.mark 63 (by decide)
  have u : Drum.mark.testBit 63 ≠ (field weigh (2+1052)).testBit 63 := by decide +kernel
  exact fun e => u (w.symm.trans (e.trans z))

private theorem earlier (h : Fall x j) {m t k r d gap : Nat} (p : Probe d gap)
    (a : t=1095*k+r) (b : r<1095) (u : t+gap<1095*m)
    {i : Int} (l : i≤j-306*↑m-↑t+↑d) :
    frame x t i=stock j (2+t) i := by
  have km : k<m := by omega
  have e : r+gap<1095 ∨ i<j-1401*↑k-1401 := by
    by_cases e : m=k+1
    · left;omega
    have : k+2≤m := by omega
    by_cases q : r+gap<1095
    · exact Or.inl q
    right; unfold Probe at p; omega
  have ub : i+↑r≤j-1401*↑k-306+↑d := by omega
  have z := (h.travel k).safe p b ub e
  have w : stock (j-1401*↑k) (2+r) = stock j (2+t) := same_stock (by omega) (by omega)
  rw [←Ruler.add,←a,w] at z
  exact z

theorem Fall.clean (h : Fall x j) {m t d gap : Nat} (p : Probe d gap)
    (u : t+gap<1095*m) {i : Int} (l : i≤j-306*↑m-↑t+↑d) :
    frame x t i=stock j (2+t) i :=
  earlier h (k:=t/1095) (r:=t%1095) p (by omega) (by omega) u l

theorem Fall.loss (h : Fall x j) {m t d gap : Nat} (p : Probe d gap)
    (u : t+gap=1095*m) :
    frame x t (j-306*↑m-↑t+↑d)≠stock j (2+t) (j-306*↑m-↑t+↑d) := by
  have z := (h.travel (m-1)).breaks p
  unfold Probe at p
  have w : stock (j-1401*↑(m-1)) (2+(1095-gap))=stock j (2+t) :=
    same_stock (by omega) (by omega)
  rw [←Ruler.add,show 1095*(m-1)+(1095-gap)=t by omega,
    show j-1401*↑(m-1)-1401+↑(gap+d)=j-306*↑m-↑t+↑d by omega,w] at z
  exact z

end Rule30.ForwardLoom.Drum
