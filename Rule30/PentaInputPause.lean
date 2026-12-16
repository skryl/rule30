import Rule30.PentaInputListen

/-! The column itself blocks another assignment during the protected
launch. No timeout or explicit lockout is added to the latch. -/
namespace Rule30.Penta.Slant.Difference.Input.Listen
open HiddenTile
open HiddenTile.Pace (roll)
set_option Elab.async false

def panel := 0x14fd1ca53f47294fd1ca53f47294fd1ca5bf47294fd1ca53f47294fd1ca53f47294f
def trail := 0xee6fc4eb5aacb5bbcf4125077fab122a0f
def after (u : Nat) := ((signature*2^136+trail) >>> (136-u))%2^24

set_option maxHeartbeats 3000000 in
theorem start : ∀ k : Fin 271,
    shot 16 (44+↑k.val)=panel.testBit k.val := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem transitions : ∀ u : Fin 136,
    update (after u.val) ((roll panel u.val).testBit (135-u.val))=after (u.val+1) ∧
    after (u.val+1)≠signature := by decide +kernel

theorem spot (t : Nat) :
    Strip (Ruler.frame (shot 16) t) 44 (271-2*t) (roll panel t) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    exact fun i l => start ⟨i,l⟩
  | succ t ih =>
    rw [show 271-2*(t+1)=271-2*t-2 by omega]
    exact ih.next

theorem delay {t : Nat} (h : t<136) :
    update (after t) (run (shot 16) t 179)=after (t+1) ∧
    after (t+1)≠signature := by
  have u := spot t (135-t) (by omega)
  rw [Ruler.frame,show (44:Int)+↑(135-t)+↑t=179 by omega] at u
  rw [u]
  exact transitions ⟨t,h⟩

end Rule30.Penta.Slant.Difference.Input.Listen
