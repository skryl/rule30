import Rule30.CompassBellCrestSelectorCode

/-!
Turning off the one launch cell leaves the ordinary idle clock.
At the very same observation time the putative output is zero,
for either arrival phase and all four pairs of operands.
-/
namespace Rule30.HiddenTile.Selector
open Ruler (frame)

def reference := braid (fun _ => false)

theorem dark (i : Int) : lamp false i=reference 0 i := by
  rw [lamp]
  split
  · subst i;decide
  rfl

theorem dormant (a b : Bool) (w : List Bool) (t : Nat) :
    ∀i≥top 0 w.length,frame (board false a b w) t i=reference t (i-top 0 w.length) := by
  induction t with
  | zero =>
    intro i l
    rw [Ruler.origin,encoded,raw,if_neg (by unfold top at *;omega),
      if_neg (by unfold top at *;omega),if_neg (by omega),dark]
  | succ t ih =>
    intro i l
    have p := advance (reference 0) t (i-top 0 w.length)
    unfold reference at *
    rw [HiddenTile.idle,HiddenTile.idle] at p
    rw [advance,ih _ l,ih _ (by omega),ih _ (by omega),
      show i+1-top 0 w.length=i-top 0 w.length+1 by omega,
      show i+2-top 0 w.length=i-top 0 w.length+2 by omega,p]

theorem darkPair (a b : Bool) (w : List Bool) (t : Nat) :
    Strip (frame (board false a b w) t) (top 0 w.length) 2 (clock false t%4) := by
  intro i hi
  rw [dormant _ _ _ _ _ (by omega),show top 0 w.length+↑i-top 0 w.length=↑i by omega,
    show (4:Nat)=2^2 by decide,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  change (clock false t).testBit ((↑i:Int)%26).toNat=_
  rw [show ((↑i:Int)%26).toNat=i by omega]

theorem darkLine (a b : Bool) (w : List Bool) (t : Nat) :
    Pace.Cold (frame (board false a b w) t) (top 0 w.length) t (line w) := by
  induction t with
  | zero =>
    rw [Ruler.origin,encoded]
    apply Balance.cold
    rw [joinPoint,widthLine]
    intro i hi
    rw [raw,if_neg (by omega),if_neg (by omega),if_pos (by unfold top;omega),
      show ((0:Int)+30+↑i-30).toNat=i by omega]
  | succ t ih => exact ih.next (darkPair _ _ _ _)

theorem control (a b : Bool) (w : List Bool) :
    run (board false a b w) (arrival w+31) (↑(arrival w)+31)=false := by
  have z : Waiting (board false a b w) 0 (phase w.length) (arrival w+31) := by
    intro t _
    have f := Difference.bottom (darkLine a b w t) (darkPair a b w t)
    have := offsetLine w
    rw [joinPoint,clock,show (t+Pace.offset (line w))%17=(phase w.length+t)%17 by omega] at f
    exact f
  have f : Strip (board false a b w) 0 30 (layer a b (phase w.length)) := by
    intro i hi
    rw [encoded,raw,if_neg (by omega),if_pos (by omega),Int.zero_add,
      show (↑i:Int).toNat=i by omega]
  have q := quiet f z (chooser w)
  rw [frame,Int.zero_add,Int.natCast_add] at q
  exact q

end Rule30.HiddenTile.Selector
