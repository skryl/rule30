import Rule30.TrackStripeInput

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

def phaseBit (u : Word) (t : Nat) (i : Int) :=
  if t%2=1 ∧ i<0 then !input u i else input u i

theorem mask (u : Word) (t : Nat) (i : Int) (l : edge u-2≤i) :
    (phaseBit u t (i+1) || phaseBit u t (i+2))=decide (i<0) := by
  have := even u
  unfold phaseBit input;unfold edge at *
  apply Bool.eq_iff_iff.mpr
  split <;> split <;> simp <;> omega

theorem frame (u : Word) (t : Nat) (i : Int) (l : edge u-2≤i) :
    Ruler.frame (input u) t i=phaseBit u t i := by
  induction t generalizing i with
  | zero =>
    simp only [Ruler.frame,run,Int.natCast_zero,Int.add_zero]
    exact Eq.symm (if_neg (by omega))
  | succ t ih =>
    have f : Ruler.frame (input u) (t+1) i =
        (Ruler.frame (input u) t i ^^
          (Ruler.frame (input u) t (i+1) || Ruler.frame (input u) t (i+2))) := by
      unfold Ruler.frame;rw [run,step,localRule]
      congr 3 <;> omega
    rw [f,ih i l,ih (i+1) (by omega),ih (i+2) (by omega),mask _ _ _ l]
    unfold phaseBit
    by_cases v : i<0
    · rw [decide_eq_true v,Bool.xor_true]
      split <;> split <;> first | rfl | omega | exact Bool.not_not _
    rw [decide_eq_false v,Bool.xor_false,if_neg (by omega),if_neg (by omega)]

theorem cycle (u : Word) (i : Int) (l : edge u-2≤i) :
    Ruler.frame (input u) 2 i=input u i := by
  rw [frame _ _ _ l,phaseBit,if_neg (by omega)]

end Rule30.TrackStripe
