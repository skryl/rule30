import Rule30.PentaTollSwiftWakeRingTap

/-!
A single altered digit persists in the moving frame and must change
an input pair at every later level. This uses finite backward
reconstruction on adjacent rays. The two compared rows can be
arbitrary to the east of the changed digit.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x y : Row} {c : State}

def Source (x y : Row) (s : Nat) (j : Int) :=
  Agree (j-1) y (ray x s) ∧ y j=(!ray x s j)

theorem isolated (x : Row) (s : Nat) (j : Int) : Source x (invert (ray x s) j) s j := by
  exact ⟨fun i l => (single _ j).2 _ (by omega),by simp [invert]⟩

theorem Bank.synced (b : Bank x c) (i s : Nat) (h : (b.cell i).tick≤s)
    (a : Source x y s (b.cell i).site) (d : Nat) :
    Agree (b.cell i).site (ray y d) (ray x (s+gap i+d)) := by
  have v : Agree (b.cell i).site y (ray x (s+gap i)) := by
    intro j l
    by_cases e : j=(b.cell i).site
    · rw [e,a.2]
      exact (b.flip i s h).symm
    rw [a.1 j (by omega),b.behind i (by omega) _ h]
  rw [Carrier.add]
  exact v.after d

theorem Bank.opposite (b : Bank x c) (i s : Nat) (h : (b.cell i).tick≤s)
    (a : Source x y s (b.cell i).site) (d : Nat) :
    ray y d (b.cell i).site=(!ray x (s+d) (b.cell i).site) := by
  rw [b.synced i s h a d _ (by omega),show s+gap i+d=s+d+gap i by omega]
  exact b.flip i _ (by omega)

theorem recoverRay (x y : Row) (j : Int) (d : Nat)
    (h : ∀ u,u≤d → ray x u j=ray y u j ∧ ray x u (j-1)=ray y u (j-1)) :
    x (j-↑d)=y (j-↑d) := by
  induction d generalizing j with
  | zero => simpa [origin] using (h 0 (by omega)).1
  | succ d ih =>
    rw [show j-↑(d+1:Nat)=j-1-↑d by omega]
    apply ih (j-1)
    intro u l
    obtain ⟨p,q⟩ := h u (by omega)
    refine ⟨q,?_⟩
    have g := (h (u+1) (by omega)).1
    rw [advance,advance,p,q] at g
    rw [show j-1-1=j-2 by omega]
    simpa [localRule] using g

theorem relay {s : Nat} {j k : Int} (g : ∀ d,ray y d j=(!ray x (s+d) j))
    (v : j≤k) (t : Nat) :
    ∃ u,t≤u ∧ u≤t+(k-j).toNat ∧
      (ray y u k≠ray x (s+u) k ∨ ray y u (k-1)≠ray x (s+u) (k-1)) := by
  apply Classical.byContradiction
  intro no
  have h (u : Nat) (l : u≤(k-j).toNat) :
      ray (ray y t) u k=ray (ray x (s+t)) u k ∧
      ray (ray y t) u (k-1)=ray (ray x (s+t)) u (k-1) := by
    rw [←Carrier.add,←Carrier.add,Nat.add_assoc s t u]
    exact ⟨Classical.byContradiction (fun bad => no ⟨t+u,by omega,by omega,.inl bad⟩),
      Classical.byContradiction (fun bad => no ⟨t+u,by omega,by omega,.inr bad⟩)⟩
  have z := recoverRay _ _ k _ h
  rw [show k-↑(k-j).toNat=j by omega,g] at z
  simp at z

theorem Bank.operands (b : Bank x c) (i s : Nat) (h : (b.cell i).tick≤s)
    (a : Source x y s (b.cell i).site) (k : Nat) (l : i<k) (t : Nat) :
    let j := (b.cell k).site
    ∃ u,t≤u ∧ u≤t+(j-1-(b.cell i).site).toNat ∧
      (ray y u (j-1)≠ray x (s+u) (j-1) ∨ ray y u (j-2)≠b.drive k (s+u)) := by
  have z := (b.ordered l).2.1
  have r := relay (b.opposite i s h a) (k:=(b.cell k).site-1) (by omega) t
  rw [show (b.cell k).site-1-1=(b.cell k).site-2 by omega] at r
  exact r

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
