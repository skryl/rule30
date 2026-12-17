import Rule30.BobbinLogicRadixRead

/-! Six literal highs per copy suffice to read the first four
base-five digits in the first five sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act below rep)
open Branch (Match rank)
set_option Elab.async false

theorem child (j : Digit) : Good (rep (base (mode j)) (copies j)) := by
  unfold Good
  decide +revert +kernel

theorem base.full (i : Mode) : Full 5 (base i) := by
  let b := base i
  let v (j : Digit) := below (rep b 25) (port j)
  have r : Relay 2 b v := by
    intro j s _
    rw [Action.extend,show act (rep b 25) (port j)=port j from Affine.three ..]
  apply Full.lift (good ((Branch.matchValid 0).refl b)) r
  intro j
  have m : Match (v j) (rep (base (mode j)) (copies j)) := base.profile i j
  exact Full.two ⟨m.1.symm ▸ (child j).1,m.2.symm ▸ (child j).2⟩

theorem base.saturated (i : Mode) : Saturated 5 (base i) :=
  fun _ l => (base.full i).cut l (by unfold rank;omega)

theorem fourDigits (p : Digit) (a b : Tape) (m n : Nat) :
    let x : Register := ⟨p,a,[1,1,2,2,4,3],b⟩
    (∀i,i≤5 → (turns (input x (n+m)) i).write=(turns (input x n) i).write)
      ↔ 625∣m := by
  exact (base.full 0).detect (x:=⟨p,a,base 0,b⟩) n m

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
