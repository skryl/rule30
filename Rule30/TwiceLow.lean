import Rule30.TwiceWrite

/-!
The low digit toggles on the first tick and again on the second.
The same pattern reappears at the read dates used for the higher bits.
Changing its first literal write changes which borrow is launched.
-/
namespace Rule30.Twice
open Packet Plan.Packed
open Diamond (Digits)
open Diagonal.Packets.Ground (right)
open Forward (put)
open Forward.Cert (edit edited)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem header_at (u : Bool) (p : Digits) (t : Nat) :
    right (seed u p) t 24=(evolve (header u) t).testBit 24 := by
  have h : Has (seed u p) 0 (62+2*t) (header u) := by
    intro i _
    have small : header u &&& ones 62=header u := by cases u <;> decide
    rw [seed,if_neg (by omega),small,show ((0:Int)+↑i).toNat=i by omega]
  have b := h.after (m:=62) t (by omega) 24 (by decide)
  unfold right
  rwa [show (0:Int)+↑t+↑(24:Nat)=24+↑t by omega,Eq.comm] at b

theorem low (u : Bool) (p : Digits) :
    Write (seed u p) 0 24 u true true := by
  constructor <;> simp only [header_at] <;> cases u <;> decide +kernel

theorem early_low (u : Bool) (p : Digits) :
    right (seed u p) 1 24=(!u) ∧ right (seed u p) 2 24=u := by
  rw [header_at,header_at]
  cases u <;> decide

theorem steer (u v : Bool) (p : Digits) :
    run (seed v p) 1=put (run (seed u p) 1) 25 (!v) := by
  have x := (reg v p).after (m:=60) 1 (by decide)
  have y := edited ((reg u p).after (m:=60) 1 (by decide)) 24 (!v)
  have z := y.replace (Nat.le_refl _)
    (show agree 60 (edit (evolve (header u) 1) 24 (!v)) (evolve (header v) 1)=true by
      cases u <;> cases v <;> decide)
  funext j
  by_cases inside : 23≤j ∧ j≤25
  · let i := (j-1).toNat
    have e := (x i (by unfold i;omega)).symm.trans (z i (by unfold i;omega))
    rw [show (0:Int)+↑(1:Nat)+↑i=j by unfold i;omega] at e
    exact e
  rw [put,if_neg (by omega)]
  apply light_cone
  intro i l h
  rw [load_low u v p,put,if_neg (by omega)]

end Rule30.Twice
