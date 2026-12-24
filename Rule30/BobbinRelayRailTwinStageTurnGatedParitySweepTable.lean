import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweep

/-!
The cursor needs just the first ten states and a repeating state. Its alternate gate input goes low within five further ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem pattern (p : Bool) (w i : Nat) (l : i<5) :
    clock p w (ray w+i)=(key p (min w 10)).testBit i := by
  by_cases h : w<10
  · have e : ∀b : Bool,∀s : Fin 10,∀j : Fin 5,
        (state b s.val).testBit (ray s.val+j.val)=(key b s.val).testBit j.val := by
      decide +kernel
    rw [fixed _ _ _ (by unfold ray;omega),Nat.min_eq_left (by omega)]
    exact e p ⟨w,h⟩ ⟨i,l⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 10≤w by omega)
  have t : ∀b : Bool,∀j : Fin 5,stripe b j.val=(key b 10).testBit j.val := by decide +kernel
  rw [late p v _ (by unfold ray;omega),Nat.min_eq_right (by omega),←t p ⟨i,l⟩]
  unfold stripe ray
  apply decide_eq_decide.mpr
  cases p <;> cases e : odd v <;> simp [odd] at e ⊢ <;> omega

theorem opens (p : Bool) (w i : Nat) (l : i<5) :
    ∃d≤5,clock p (w+d) (ray w+i-1)=false := by
  by_cases h : w<10
  · have e : ∀b : Bool,∀s : Fin 10,∀j : Fin 5,¬∀d : Fin 6,
        (state b (s.val+d.val)).testBit (ray s.val+j.val-1)=true := by
      decide +kernel
    apply Classical.byContradiction
    intro g
    apply e p ⟨w,h⟩ ⟨i,l⟩
    intro d
    dsimp only
    rw [←fixed _ _ _ (by unfold ray;omega)]
    cases k : clock p (w+d.val) (ray w+i-1) with
    | true => rfl
    | false => exact False.elim (g ⟨d.val,by omega,k⟩)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 10≤w by omega)
  let j := ray (10+v)+i-1
  have e : clock p (10+v) j=stripe ((!p) ^^ odd v) j :=
    late p v _ (by unfold j ray;omega)
  have f : clock p (10+v+1) j=(!clock p (10+v) j) := by
    rw [Nat.add_assoc,late p (v+1) _ (by unfold j ray;omega),e,Parity.flip,
      show ((!p) ^^ (!odd v))=(!((!p) ^^ odd v)) by cases p <;> cases odd v <;> rfl,switches]
  cases g : clock p (10+v) j with
  | false => exact ⟨0,by decide,g⟩
  | true =>
    rw [g] at f
    exact ⟨1,by decide,f⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
