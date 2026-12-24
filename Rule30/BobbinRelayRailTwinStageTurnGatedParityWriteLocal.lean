import Rule30.BobbinRelayRailTwinStageTurnGatedParityWrite

/-!
A five-tick two-target argument produces a genuine divergence from identical stored bits, regardless of the rest of either tape.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Field} {r : Nat}

theorem equal (a : Regular x) (b : Regular y)
    (p : ∀i≤4,x i 1≠y i 1) (v : x 0 0=false) (w : y 0 0=false)
    (h : Quiet x y 2) (k : 1≤r) (l : r≤5) :
    x r 2=y r 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases u : r=0
    · subst r
      exact together (i:=0) a b h (by decide) (p 0 (by decide)) v w
    exact hold h (by omega) (ih (by omega) (by omega))

theorem skip (a : Regular x) (b : Regular y)
    (p : ∀i≤4,x i 1≠y i 1) (v : x 0 0=false) (w : y 0 0=false)
    (h : Quiet x y 2) (k : 1≤r) (l : r≤4) :
    x (r+1) 2=(!x r 2) := by
  have g := equal a b p v w h k (Nat.le_trans l (by decide))
  have z := hold h l g
  rw [a r 0,b r 0] at z
  rw [a r 0]
  exact high (p r l) g z

theorem conflict (a : Regular x) (b : Regular y) (p : ∀i≤4,x i 1≠y i 1)
    (v : x 0 0=false) (w : y 0 0=false) (h : Quiet x y 2)
    (k : 1≤r) (l : r≤2) (z : x r 2=false) : Hit x y r 3 ∨ Hit x y (r+2) 3 := by
  by_cases f : Hit x y r 3
  · exact Or.inl f
  have E {s : Nat} := equal (r:=s) a b p v w h
  have S {s : Nat} := skip (r:=s) a b p v w h
  have s : x (r+1) 2=true := by rw [S k (by omega),z];rfl
  have t : x (r+2) 2=false := by rw [S (s:=r+1) (by omega) (by omega),s];rfl
  have d : y r 2=false := (E k (by omega)).symm.trans z
  have u : y (r+1) 2=true := (E (s:=r+1) (by omega) (by omega)).symm.trans s
  have q : y (r+2) 2=false := (E (s:=r+2) (by omega) (by omega)).symm.trans t
  have same : x (r+1) 3=y (r+1) 3 := by
    have g : x r 3=y r 3 → x (r+1) 3=y (r+1) 3 :=
      fun v => Decidable.byContradiction (fun z => f ⟨v,z⟩)
    rw [a r 1,b r 1,z,d,Bool.false_or,Bool.false_or] at g ⊢
    exact both (p r (by omega)) g
  have old : x (r+2) 3=y (r+2) 3 := by
    rw [a (r+1) 1,b (r+1) 1,s,u,Bool.true_or,Bool.true_or,same]
  right
  refine ⟨old,?_⟩
  rw [a _ 1,b _ 1,t,q,Bool.false_or,Bool.false_or,old]
  intro e
  exact p _ (by omega) (Bool.xor_right_inj.mp e)

theorem localWrite (a : Regular x) (b : Regular y) (p : ∀i≤4,x i 1≠y i 1)
    (v : x 0 0=false) (w : y 0 0=false) :
    ∃r≤4,Hit x y r 2 ∨ (Hit x y r 3 ∧ x r 2=y r 2) := by
  by_cases h : Quiet x y 2
  · obtain ⟨r,k,l,z⟩ : ∃r,1≤r ∧ r≤2 ∧ x r 2=false := by
      cases e : x 1 2 with
      | false => exact ⟨1,by decide,by decide,e⟩
      | true =>
        exact ⟨2,by decide,by decide,by rw [skip (r:=1) a b p v w h (by decide) (by decide),e];rfl⟩
    rcases conflict a b p v w h k l z with f|f
    · exact ⟨r,by omega,Or.inr ⟨f,equal a b p v w h (by omega) (by omega)⟩⟩
    exact ⟨r+2,by omega,Or.inr ⟨f,equal a b p v w h (by omega) (by omega)⟩⟩
  apply Classical.byContradiction
  intro e
  exact h (fun r l g => e ⟨r,l,Or.inl g⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
