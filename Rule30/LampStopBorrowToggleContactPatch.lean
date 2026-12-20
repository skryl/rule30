import Rule30.LampStopBorrowToggleContactStart

/-!
Exactly 127 sites immediately west of the input can be fixed
without specifying a single command of the stationary program.
The top bit of the resulting 128-site strip is the sole data bit.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact
open HiddenTile
open Birch (sameRewind)
open Restart (under)
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 200000000

def patch := 0x901912a96fe32f589da113fdbc8a6e0

variable {x y : Row} {i : Int} {b : Bool}

private theorem closed (w : Word)
    (h : ∀r,i+24≤r → r≤0 → x r=y r) : plant w x i=plant w y i := by
  rw [plant,plant]
  split
  · rw [under,under]
    apply sameRewind
    intro r u
    exact h _ (by omega) (by omega)
  rfl

private theorem close (w : Word) (d : Nat) (j : Int)
    (h : ∀r,i+↑d≤r → r<j → x r=y r) : block w d j x i=block w d j y i := by
  rw [block,block]
  split
  · rw [under,under]
    apply sameRewind
    intro r u
    exact h _ (by omega) (by omega)
  rfl

theorem common_patch (x y : Row) (l : -120≤i) : launch x i=launch y i := by
  unfold launch target lower hold middle last
  apply close
  intro r q _
  apply close
  intro s a _
  apply closed
  intro t h _
  apply closed
  intro j w _
  apply closed
  intro k g _
  rw [face,face,if_neg (show ¬k< -23 by omega),if_neg (show ¬k< -23 by omega)]

private theorem check : ∀n : Fin 127,
    launch (fun _ => false) (-120+↑n.val)=patch.testBit n.val := by decide +kernel

theorem packed (y : Row) : Strip (launch y) (-120) 127 patch := by
  intro n h
  rw [common_patch y (fun _ => false) (by omega)]
  exact check ⟨n,h⟩

theorem fixed (h : ∀i,i<7 → x i=launch y i) : Strip x (-120) 127 patch := by
  intro n l
  rw [h _ (by omega)]
  exact packed y n l

theorem window (h : ∀i,i<7 → x i=launch y i) (e : x 7=b) :
    Strip x (-120) 128 (2^127*b.toNat+patch) := by
  have u : Strip x 7 1 b.toNat := by
    intro n l
    rw [show n=0 by omega,Int.natCast_zero,Int.add_zero,e]
    cases b <;> rfl
  exact Pace.join (j:=7) (l:=127) (fixed h) u (by decide)

end Rule30.LampStop.Borrow.Toggle.Contact
