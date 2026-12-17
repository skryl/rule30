import Rule30.PentaTollSwiftWakeRingCarry

/-!
Choose the ray at most eight positions west of the lower digit
that has the same residue modulo eight as the upper digit. This
physical reference already repeats after the lower half-period.
A differing output therefore forces a mismatch in the strip
between the two levels and a report at the stationary receiver.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {x : Row} {c : State}

theorem Bank.behind (b : Bank x c) (i : Nat) {j : Int} (l : j<(b.cell i).site) :
    Repeats x j (b.cell i).tick (gap i) := by
  have a : Repeats x ((b.cell i).site-1) (b.cell i).tick (gap i) := by
    intro t h
    rw [(b.exact i).1.1 _ (by omega),(b.exact i).1.1 t h]
    rfl
  have r : Repeats x ((b.cell i).site-1-1) (b.cell i).tick (gap i) := by
    rw [show (b.cell i).site-1-1=(b.cell i).site-2 by omega]
    exact b.same i
  exact a.west r (by omega)

theorem Bank.back (b : Bank x c) (i : Nat) {t : Nat} (u : (b.cell i).tick≤t)
    {j : Int} (l : j<(b.cell i).site) (m : Nat) :
    ray x (t+gap i*m) j=ray x t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,b.behind i l _ (by omega),ih]

noncomputable def Bank.tap (b : Bank x c) (i : Nat) :=
  (b.cell (i+1)).site-8*(((b.cell (i+1)).site-(b.cell i).site)/8+1)

theorem Bank.near (b : Bank x c) (i : Nat) :
    (b.cell i).site-8≤b.tap i ∧ b.tap i<(b.cell i).site ∧
    b.tap i%8=(b.cell (i+1)).site%8 := by
  unfold Bank.tap
  omega

theorem Link.stable {b : Bank x c} {i t : Nat} (g : Link b i t) (m : Nat) :
    ray x (t+gap i*m+1) (b.tap i)=ray x (t+1) (b.tap i) := by
  have l := Nat.le_trans (b.ordered (show i<i+1 by omega)).2.2 g.1
  rw [show t+gap i*m+1=t+1+gap i*m by omega,b.back i (by omega) (b.near i).2.1 m]

theorem chain (x : Row) (q : Int) (n : Nat) (d : x (q+8*↑n)≠x q) :
    ∃ j,q<j ∧ j≤q+8*↑n ∧ mismatch x j := by
  induction n with
  | zero => simp at d
  | succ n ih =>
    by_cases z : x (q+8*↑n)=x q
    · refine ⟨q+8*↑(n+1:Nat),by omega,by omega,?_⟩
      rwa [mismatch,show q+8*↑(n+1:Nat)-8=q+8*↑n by omega,z]
    obtain ⟨j,l,v,h⟩ := ih z
    exact ⟨j,l,by omega,h⟩

theorem strip {i j q : Int} (l : q≤j) (r : j≤i) (z : q%8=j%8) (d : x j≠x q) :
    ∃ k,q<k ∧ k≤j ∧ mismatch x k ∧ ∃ u,u≤(i-k).toNat ∧ alarm (run x u) i := by
  have a : q+8*↑((j-q)/8).toNat=j := by omega
  obtain ⟨k,b,v,h⟩ := chain x q ((j-q)/8).toNat (by rwa [a])
  exact ⟨k,b,by omega,h,report h (by omega)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
