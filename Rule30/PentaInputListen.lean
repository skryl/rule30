import Rule30.PentaInputResult

/-! The most recent 24 values of site 179 suffice to recognize an
input opportunity. The history register starts at zero. -/
namespace Rule30.Penta.Slant.Difference.Input.Listen
set_option Elab.async false

def signature := 0x1bafea
def update (x : Nat) (b : Bool) := (2*x+b.toNat)%2^24

/-- Packed normal readings for the proof only, most recent last. -/
def table := 0x172fea1fb12ace0d551e05e4481f626ebfa9b93ea1cb12acec6d51e35e44817b26ebd81b93e05cb1287ec6d5f835e47817b2607d81bafea
def late (t : Nat) := ((table*2^442+table) >>> (442-t))%2^24
def reference (t : Nat) :=
  if t<24 then (table >>> (442-t))%2^24 else late (t%442)

theorem early : ∀ k : Fin 24,
    update (reference k.val) (ground k.val 179)=reference (k.val+1) ∧
    reference (k.val+1)≠signature := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 7000000 in
theorem cyclic : ∀ k : Fin 442,
    update (late k.val) (ground k.val 179)=late ((k.val+1)%442) ∧
    (late ((k.val+1)%442)=signature ↔ (k.val+1)%442=0) := by decide +kernel

theorem stepRef (t : Nat) :
    update (reference t) (ground t 179)=reference (t+1) ∧
    (reference (t+1)=signature ↔ (t+1)%442=0) := by
  by_cases h : t<24
  · have e := early ⟨t,h⟩
    exact ⟨e.1,iff_of_false e.2 (by omega)⟩
  have e : ground t 179=ground (t%442) 179 := by
    unfold ground reading HiddenTile.lane HiddenTile.clock
    rw [show t%442%17=t%17 by omega,
      show (179-↑(t%442)-90:Int)%26=(179-↑t-90)%26 by omega]
  have b := cyclic ⟨t%442,by omega⟩
  simp only [reference,if_neg h,if_neg (show ¬t+1<24 by omega),e,
    show (t+1)%442=(t%442+1)%442 by omega]
  exact b

end Rule30.Penta.Slant.Difference.Input.Listen
