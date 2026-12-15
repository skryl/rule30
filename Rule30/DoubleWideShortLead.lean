import Rule30.DoubleWideShortCode

/-!
No adaptive six-read match can begin at the controller. With two
or more ticks remaining, the bottom two rays are irrelevant.
-/
namespace Rule30.Double.Wide
open Rotor.Front.Pair.Compass.Four (sweep)

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
private theorem lower : ∀ a : Fin 16, ∀ p q : Bool, ∀ d : Fin 4, ∀ j : Fin 2,
    short (fun i => early (4*(Port.mk a p q).code+d.val) (j.val+i))=0 := by
  exact of_decide_eq_true rfl

private theorem upper : ∀ a : Fin 16, ∀ p q : Bool, ∀ j : Fin 28,
    short (fun i => early (4*(Port.mk a p q).code) (2+(j.val+i)))=0 := by
  exact of_decide_eq_true rfl

private theorem upper_bits (u : Port) (d : Fin 4) (j : Nat) :
    early (4*u.code+d.val) (2+j)=early (4*u.code) (2+j) := by
  have e : (4*u.code+d.val) >>> 2=(4*u.code) >>> 2 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  rw [early,early]
  split
  · rw [← Nat.testBit_shiftRight,← Nat.testBit_shiftRight,← power_sweep,
      ← power_sweep,power_shift,power_shift,e]
  rfl

private theorem table (u : Port) (d : Fin 4) (j : Fin 30) :
    short (fun i => early (4*u.code+d.val) (j.val+i))=0 := by
  by_cases l : j.val<2
  · exact lower u.a u.p u.q d ⟨j.val,l⟩
  obtain ⟨k,e⟩ : ∃ k : Fin 28, j.val=2+k.val := ⟨⟨j.val-2,by omega⟩,by simp;omega⟩
  rw [e]
  simp only [Nat.add_assoc,upper_bits]
  exact upper u.a u.p u.q k

theorem short_before (m : Mask.Table) (s : State) (X : Nat → Bool)
    (h : ∀ j, X j=if j<30 then (power (4002-j) (code m s)).testBit j else false)
    (j : Nat) : short (fun i => X (j+i))=0 := by
  by_cases l : j<30
  · obtain ⟨u,d,e⟩ := Wide.split m (iterateSource (Mask.step m) s 62)
    have r (i : Nat) (_ : i<9) : X (j+i)=early (4*u.code+d.val) (j+i) := by
      rw [h,early]
      split
      · rw [show 4002-(j+i)=64*62+(34-(j+i)) by omega,power_plus,power_sweep,
          power_sweep,code_steps,e]
      · rfl
    rw [short_eq r]
    exact table u d ⟨j,l⟩
  apply short_dark
  rw [Nat.add_zero,h,if_neg l]

end Rule30.Double.Wide
