import Rule30.CompassBellApertureSevenSoundPortTideLate
import Rule30.RulerReturn

/-!
The three-site gap every two even returns from Forward Balance,
here on any Fast Clock. We need room for a complete 41-site Canal
crossing and a return to the original 13-clock along a single wall.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

variable (c : Clock)

theorem space {j : Nat} (h : 0<j) : c.tap (j+2) ≤ c.tap j-3 := by
  have a := c.decrease j
  have b : c.tap (j+2)<c.tap (j+1) := c.decrease (j+1)
  by_cases z : c.tap (j+2)≤c.tap j-3
  · exact z
  have y : c.tap (j+1)=c.tap j-1 := by omega
  have u : c.tap (j+2)=c.tap j-2 := by omega
  let T := c.P*2^j
  have e : T%2=0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    unfold T
    rw [show c.P*2^(k+1)=c.P*2^k*2 by rw [Nat.pow_succ,←Nat.mul_assoc]]
    omega
  have f : Rightmost c.x (c.row (2^(j+1))) (c.tap j-1) := by
    rw [←y]
    exact ⟨Ne.symm (c.change _).1,fun i l => ((c.change _).2 i l).symm⟩
  have t : Rightmost (frame c.x T) c.x (c.tap j) := c.change j
  have r := Ruler.Logic.repeats t e f 1
  have g : T*(2*1)=c.P*2^(j+1) := by rw [Nat.mul_one,Nat.pow_succ,←Nat.mul_assoc]
  simp only [Ruler.Logic.delta,Ruler.origin,g] at r
  rw [←u,←Clock.row,←c.add,Rotor.Front.Pair.Compass.Queue.repeated] at r
  have m := (c.change (j+2)).1
  exact False.elim (m ((show ∀a b d : Bool,(a^^b)=(d^^a) → b=d by decide) _ _ _ r))

theorem pitch {j : Nat} (h : 0<j) (m : Nat) :
    c.tap (j+2*m) ≤ c.tap j-3*↑m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have d := space c (j:=j+2*m) (by omega)
    rw [show j+2*(m+1)=j+2*m+2 by omega]
    omega

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
