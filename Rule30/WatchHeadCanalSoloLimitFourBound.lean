import Rule30.WatchHeadCanalSoloLimitFourDrop

/-! No four empty apertures 22 ticks apart. No hypothesis on the
background, the earlier history or any intervening observations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

def Three (x : Row) (j : Int) :=
  Miss x j ∧ Miss (run x 22) (j+2) ∧ Miss (run x 44) (j+4)

variable {x : Row} {j : Int}

theorem ceiling (x : Row) (j : Int) : rank (label x j)≤2 :=
  (show ∀p : Fin 32,rank p.val≤2 by decide +kernel) ⟨_,low x j⟩

theorem Three.ranks (h : Three x j) :
    rank (label x j)=2 ∧ rank (label (run x 22) (j+2))=1 ∧
    rank (label (run x 44) (j+4))=0 := by
  have a := h.1.drop h.2.1
  have b : rank (label (run x 44) (j+4))<rank (label (run x 22) (j+2)) := by
    rw [show (44:Nat)=22+22 by decide,run_add,show j+4=j+2+2 by omega]
    apply h.2.1.drop
    rw [←run_add,show j+2+2=j+4 by omega]
    exact h.2.2
  have c := ceiling x j
  omega

theorem Three.fourth (h : Three x j) : ¬Miss (run x 66) (j+6) := by
  intro e
  rw [show (66:Nat)=44+22 by decide,run_add,show j+6=j+4+2 by omega] at e
  have f := h.2.2.drop e
  rw [h.ranks.2.2] at f
  omega

theorem literal (x : Row) (t : Nat) (j : Int) :
    ¬∀r : Fin 4,Miss (run x (t+22*r.val)) (j+2*↑r.val) := by
  intro g
  have p : Three (run x t) j := by
    refine ⟨?_,?_,?_⟩
    · simpa [run] using g 0
    · rw [←run_add]
      simpa using g 1
    rw [←run_add]
    exact g 2
  apply p.fourth
  rw [←run_add]
  exact g 3

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
