import Rule30.CompassQueueFlareResendTrainPackets

/-! The entire stationary packet signature is absent forever
on the zero input. The detector remains silent as well. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem excluded : ∀ j : Fin 11,∀ v : Fin 512,
    (shield j.val).testBit v.val=true →
      bit (18+39*↑j.val-1)=true ∨ v.val%8≠0 := by decide +kernel

theorem protectedWord (h : Rounds.Protected x (n+1) j) : word x (site n+9) 4≠0 := by
  intro y
  have u := excluded ⟨j%11,by omega⟩ ⟨word x (gate (n+1)) 9,short ..⟩ h.2
  dsimp only at u
  rcases u with u|u
  · have q := h.1 (site n+9) (by unfold gate site;omega)
    rw [show 18+39*↑(j%11)+(site n+9-gate (n+1))=
      18+39*↑(j%11)-1 by unfold gate site;omega,u] at q
    have p := word_bit x (site n+9) (show 0<4 by decide)
    rw [y,Int.natCast_zero,Int.add_zero,q] at p
    contradiction
  have p := tail x (site n+9) 3
  rw [y,show site n+9+1=gate (n+1) by unfold gate site;omega] at p
  exact u ((Port.shrink x (gate (n+1)) 9 3 (by decide)).trans p.symm)

variable (n : Nat)

theorem quiet : ¬rings (board n false) :=
  Rounds.silent (ready n false) (top n false) (by decide +kernel)

theorem absent (t : Nat) : ¬packet (run (board n false) t) (site n) := by
  by_cases e : t<9
  · have u : trace (fun _ => false) 0 1 (fuel false)=true := by decide +kernel
    exact fun p => Bool.false_ne_true ((complete (ready n false) (top n false) u t (by omega)).mp p)
  have g := Rounds.closes (ready n false) (top n false) (by decide +kernel)
  have v := Rounds.persist g (t+1-9)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact fun p => protectedWord v (zero p)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train
