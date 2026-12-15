import Rule30.CompassQueueFlareBeacon

/-! The initial strip is fixed for each program. Installing the
second input symbol changes exactly one physical cell, eleven
sites above the future generated-head trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def endpoint : Row := fun i =>
  if i<6 then bit (18+(i-6)) else (final false).testBit (i-6).toNat

theorem baseEnd : Base endpoint 6 18 := by
  intro i h;rw [endpoint,if_pos h]

theorem topEnd : Top endpoint 6 (final false) := by
  intro i
  rw [endpoint,if_neg (by omega),show (6+↑i-6:Int).toNat=i by omega]

theorem blankEnd (i : Int) (l : 31≤i) : endpoint i=false := by
  rw [endpoint,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show final false<2^25 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

variable (k : Nat) (b : Bool)

def base := Back.prepare endpoint 31 (ticks k)
def board : Row := if b then Copy.flip (base k) (pos k+11) else base k
def border : Int := 6-32*↑(ticks k)-((18-71*↑(ticks k)-47)%143)

theorem endRun : run (base k) (ticks k)=endpoint := (Back.earlier blankEnd _).1

theorem initial : Top (base k) (pos k) (high false) := by
  apply Rejoin.rewind (t:=ticks k) (d:=32-↑(ticks k))
  · intro i l;exact (Back.earlier blankEnd (ticks k)).2 _ (by omega)
  rw [arrived]
  apply Rejoin.moving (i:=6) _ (by unfold pos;omega)
  rw [endRun]
  exact topEnd

theorem top : Top (board k b) (pos k) (high b) := by
  cases b
  · exact initial k
  intro i
  rw [board,if_pos rfl,Copy.flip,initial,show high true=high false ^^^ 2^11 by decide,
    Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem inputCell : board k b (pos k+11)=b := by
  have z := top k b 11
  cases b <;> exact z

theorem outside (i : Int) (h : i≠pos k+11) : board k b i=base k i := by
  cases b <;> simp [board,Copy.flip,h]

theorem wall : Base (board k b) (border k) 47 := by
  have h : Base (run (base k) (ticks k)) 6 18 := by rw [endRun];exact baseEnd
  intro i l
  unfold border at l ⊢
  rw [outside k b i (by unfold pos;omega),Back.past h i (by omega)]
  apply same
  omega

theorem blank (i : Int) (l : pos k+25≤i) : board k b i=false := by
  have h := top k b (i-pos k).toNat
  rw [show pos k+↑(i-pos k).toNat=i by omega] at h
  rw [h]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show high b<2^25 by cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem atTime (s : Nat) (l : s≤ticks k) :
    Top (run (board k b) s) 6 (Ray.walk (high b) s >>> (ticks k-s)) := by
  intro i
  have h := (((top k b).run s).higher (ticks k-s)) i
  rw [frame,show pos k+↑(ticks k-s:Nat)+↑i+↑s=6+↑i by unfold pos;omega] at h
  exact h

theorem here : Top (run (board k b) (ticks k)) 6 (final b) := by
  have h := atTime k b (ticks k) (Nat.le_refl _)
  rwa [arrived,Nat.sub_self,Nat.shiftRight_zero] at h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
