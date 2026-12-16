import Rule30.MovingReelRetryHeader

/-! Every comparison needed through the selected command fits in
the physical moving half-line. The auxiliary completion at negative
indices is never queried, even for the reference comparison. -/
namespace Rule30.MovingReel
namespace Retry
namespace Bridge
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age capacity bits parse)
open Ruler (frame)
open Copper.Fuse (count epoch)
open Pulse (Word)

variable (n : Nat) (v : Bool)

def liveRow (t : Nat) : Row := frame (row n v) (128*t)

theorem zone (j : Nat) (l : j≤depth n) :
    17*((dock n).time+24)+2*(128*2^j)+600≤6*(dock n).m := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) l
  change 17*(128*epoch n true+24)+2*(128*2^j)+600≤6*length n
  unfold length;omega

theorem room (j : Nat) (l : j≤depth n) : 0≤(gauge n v).tap j := by
  have h := (dock n).physical v j (zone n j l)
  apply Int.le_of_not_gt
  intro e
  apply h
  let i := (dock n).phase%14
  have z := ((gauge n v).change j).2 i (by unfold i;omega)
  rw [Clock.row,show (gauge n v).P=128 by rfl,
    show (gauge n v).x=(dock n).countRow v by rfl] at z
  rw [Dock.sample _ _ _ _ (by unfold i;omega),Dock.same _ _ _ (by unfold i;omega)] at z
  exact z

theorem present (t : Nat) (i : Int) (h : 0≤i) :
    (gauge n v).row t i=liveRow n v t i := (dock n).sample v _ i h

theorem actual (j : Nat) (l : j≤depth n) :
    Rightmost (liveRow n v (2^j)) (row n v) ((gauge n v).tap j) := by
  have g := room n v j l
  apply Copper.GuardMeet.transfer ((gauge n v).change j)
  exact fun i k => ((dock n).same v i (by omega)).symm

theorem bound (k : Nat) (l : k≤count n) (w : Word)
    (h : w.length≤capacity (gauge n v) 18 k) :
    bits (gauge n v) 18 k w≤depth n := by
  rw [bits,Nat.max_eq_left h,capacity,show (gauge n v).E=age 0 (word n v) by rfl]
  unfold depth;cases v <;> omega

theorem testBand (t a j : Nat) (l : j≤depth n) :
    (gauge n v).check (liveRow n v t) a j=true ↔
      (gauge n v).matchesAt (liveRow n v t)
        (liveRow n v ((gauge n v).offset a j)) j=true := by
  have z := room n v j l
  rw [Clock.check,Clock.band,Clock.band]
  constructor
  · intro h i g e
    exact (h i g e).trans (present n v _ i (by omega))
  intro h i g e
  exact (h i g e).trans (present n v _ i (by omega)).symm

theorem trueBand (t a j : Nat) (l : j≤depth n) :
    (gauge n v).check (liveRow n v t) a j=true ↔
      (gauge n v).check ((gauge n v).row t) a j=true := by
  have z := room n v j l
  rw [Clock.check,Clock.check,Clock.band,Clock.band]
  constructor
  · intro h i g e
    rw [present _ _ _ i (by omega)]
    exact h i g e
  intro h i g e
  rw [←present _ _ _ i (by omega)]
  exact h i g e

theorem transmitted (t k : Nat) (l : k≤count n) (w : Word)
    (h : w.length≤capacity (gauge n v) 18 k) :
    parse (gauge n v) 18 (liveRow n v t) k w=true ↔
      parse (gauge n v) 18 ((gauge n v).row t) k w=true :=
  trueBand n v _ _ _ (bound n v k l w h)

end Bridge
end Retry
end Rule30.MovingReel
