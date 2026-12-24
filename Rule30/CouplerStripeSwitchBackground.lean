import Rule30.CouplerStripeSwitchTable

/-! The same western period works for every choice of the six
literal inputs. Its time evolution is verified directly. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 4500000
open Carrier (ray Agree)

def address (j : Int) := ((49-j)%980).toNat
def template (j : Int) := column table (address j)
def background (j : Int) := base.testBit (address j)

theorem localChecks (i : Fin 980) :
    base.testBit i.val=bit (column table i.val) 0 ∧
      Rule (column table ((i.val+2)%980)) (column table ((i.val+1)%980))
        (column table i.val) := by
  decide +revert +kernel

theorem checks (j : Int) :
    background j=bit (template j) 0 ∧ Rule (template (j-2)) (template (j-1)) (template j) := by
  have e := localChecks ⟨address j,by unfold address;omega⟩
  unfold background template
  rw [show address (j-2)=(address j+2)%980 by unfold address;omega,
    show address (j-1)=(address j+1)%980 by unfold address;omega]
  exact e

theorem period (j : Int) : background (j+980)=background j := by
  rw [background,background,show address (j+980)=address j by unfold address;omega]

theorem evolves (t : Nat) (j : Int) : ray background t j=bit (template j) t := by
  induction t generalizing j with
  | zero => simpa [ray,Rule30.run] using (checks j).1
  | succ t ih =>
    rw [Carrier.advance,ih,ih,ih,(checks j).2.ticks (small _ _)]

theorem west {x : Row} (h : Agree (-2) x background) (j : Int) (l : j≤ -2) :
    Wave x j 0 (template j) := by
  intro t _
  rw [h.after t j l,evolves]

end Rule30.WriteChain.Switch
