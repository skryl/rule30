import Rule30.CouplerStripeSwitchTowerLadder

/-! At a settled upper controller the instruction stream has
the exact period. The factor seven follows by recovering a
primitive seven-phase word in the fixed western exterior. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Quartet (Source word)

theorem twelve (t : Nat) : bit 12 t=true ↔ t%7=2 ∨ t%7=3 := by
  have h (i : Fin 7) : (12:Nat).testBit i.val=true ↔ i.val=2 ∨ i.val=3 := by
    decide +revert +kernel
  exact h ⟨t%7,by omega⟩

variable {x : Row} {i : Int} {s d a n : Nat}

theorem seven (w : Agree (-2) x background)
    (e : ∀t,a≤t → ray x (t+d) (-2)=ray x t (-2)) : 7 ∣ d := by
  have b := west w (-2) (by decide)
  rw [show template (-2)=12 by decide] at b
  have f (r : Nat) (z : r=2 ∨ r=3) :
      (7*a+r+d)%7=2 ∨ (7*a+r+d)%7=3 := by
    apply (twelve _).mp
    rw [←b _ (by omega),e _ (by omega),b _ (by omega),twelve]
    omega
  have u := f 2 (Or.inl rfl)
  have v := f 3 (Or.inr rfl)
  omega

theorem factor (n d : Nat) (l : 7 ∣ d) (e : ¬2*span n ∣ d) :
    ∃j k,d*j=span n*(2*k+1) := by
  obtain ⟨r,rfl⟩ := l
  have a : ¬2^(n+1) ∣ r := by
    intro g
    apply e
    rw [span,show 2*(7*2^n)=7*2^(n+1) by rw [Nat.pow_succ];omega]
    exact Nat.mul_dvd_mul_left 7 g
  obtain ⟨j,k,z⟩ := Quartet.multiple n r a
  exact ⟨j,k,by rw [span,Nat.mul_assoc,z,Nat.mul_assoc]⟩

theorem sourceLeast (h : Source x s i (span n)) (w : Agree (-2) x background)
    (l : 0≤i) (d a : Nat) (same : ∀u,a≤u → ray x (u+d) i=ray x u i) :
    2*span n ∣ d := by
  have p : Quartet.Signal.Prefix x x d 0 i i (s+a) := by
    constructor
    · intro t k
      rw [Nat.add_comm,Nat.zero_add,same _ (by omega)]
    intro t k
    rw [h.zero _ (by omega),h.zero _ (by omega)]
  have g : 7 ∣ d := by
    apply seven w (a:=s+a)
    intro t k
    have f := p.west (-2) (by omega) t k
    rwa [show i+(-2-i)= -2 by omega,Nat.zero_add,Nat.add_comm d] at f
  have repeats (m : Nat) : ray x (s+a+d*m) i=ray x (s+a) i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,same _ (by omega),ih]
  apply Classical.byContradiction
  intro z
  obtain ⟨j,k,q⟩ := factor n d g z
  have v := repeats j
  rw [q,h.alternate (by omega)] at v
  exact (show ∀b : Bool,(!b)≠b by decide) _ v

theorem least (h : Source x s i (span n)) (w : Agree (-2) x background)
    (l : 0≤i) (d a : Nat) (e : ∀u,a≤u → word x i (u+d)=word x i u) :
    2*span n ∣ d := by
  apply sourceLeast h w l d a
  intro u z
  apply Quartet.recover
  intro j _
  rw [show u+d+j=u+j+d by omega,e _ (by omega)]

end Rule30.WriteChain.Switch.Tower
