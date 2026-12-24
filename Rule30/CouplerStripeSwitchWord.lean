import Rule30.CouplerStripeSwitchViews

/-! The raw word 001000010 cannot occur anywhere in the idle
orbit. In an active strip it first reaches a fixed site in one
of two contexts. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 8000000
def datum (i : Nat) := (66:Nat).testBit i

def Idle (j t : Nat) :=
  ∀i : Fin 9,bit (column table ((j+i.val)%980)) t=datum i.val

def Pattern (b : Bool) (j : Nat) :=
  ∀i : Fin 9,bit (view b (↑j-↑i.val)) (1902+j)=datum i.val

def index (b : Bool) : Nat := if b then 51 else 179

theorem positions (b : Bool) : (↑(index b):Int)<limit b := by cases b <;> decide

theorem matchAt (b : Bool) :
    Pattern b (index b) ∧ bit (view b (↑(index b)-10)) (1902+index b)=(!b) := by
  unfold Pattern
  cases b <;> decide +kernel

theorem beforeAt (b : Bool) (j : Nat) (l : j<index b) : ¬Pattern b j := by
  cases b
  · have a (i : Fin 179) : ¬Pattern false i.val := by
      unfold Pattern
      decide +revert +kernel
    exact a ⟨j,l⟩
  have a (i : Fin 51) : ¬Pattern true i.val := by
    unfold Pattern
    decide +revert +kernel
  exact a ⟨j,l⟩

theorem missing (j : Fin 980) (p : Fin 7) : ¬Idle j.val p.val := by
  unfold Idle
  decide +revert +kernel

end Rule30.WriteChain.Switch
